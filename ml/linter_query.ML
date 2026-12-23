(*  Title:      isabelle_linter/ml/linter_query.ML

Print functions that src/core/pide.scala attaches to commands as overlays, to ask the prover
questions about one lemma or step; each takes INSTANCE and TIMEOUT_MS before its own arguments.
*)

structure Linter_Query =
struct

(** running a step or a lemma **)

(*Physical: a plain timeout is postponed by GC time, so under heap pressure it runs far too long.*)
fun timed limit f =
  let
    val start = Timing.start ();
    val res = Exn.result (Timeout.apply_physical limit f) ();
  in (res, Timing.result start) end;

(*A timeout must never count as a failure.*)
fun verdict (Exn.Res _) = "closes"
  | verdict (Exn.Exn exn) =
      if Exn.is_interrupt_proper exn then Exn.reraise exn
      else
        (case exn of
          Timeout.TIMEOUT _ => "timeout"
        | _ => if String.isSubstring "Timeout" (Runtime.exn_message exn) then "timeout" else "fails");

(*Why a question failed, so that the log tells an interrupted proof from one that does not work.*)
fun failure (res as Exn.Exn exn) =
      if verdict res <> "fails" then []
      else
        let val msg = Library.trim_line (XML.content_of (YXML.parse_body (Runtime.exn_message exn)))
        in [("message", if size msg > 200 then String.substring (msg, 0, 200) else msg)] end
  | failure _ = [];

fun parse_methods thy text =
  let
    val toks = Token.explode (Thy_Header.get_keywords thy) Position.none text |> filter Token.is_proper;
  in
    (case Scan.read Token.stopper (Method.parse -- Scan.option Method.parse) toks of
      SOME methods => methods
    | NONE => error ("Cannot parse proof methods " ^ quote text))
  end;

(*A toplevel goal is at the bottom of the proof stack.*)
fun run_on pre text () =
  let val methods = parse_methods (Proof.theory_of pre) text in
    if can (Proof.assert_bottom true) pre
    then ignore (Proof.global_terminal_proof methods pre)
    else ignore (Proof.local_terminal_proof methods pre)
  end;

(*A theory command in the text starts from this theory.*)
fun init_theory thy () = {skip_theory = false, theory = thy};

fun run_by st = run_on (Toplevel.proof_of st);

(*No position, or the markup would go into the theory; forked proofs must finish too.*)
fun run_state st0 text () =
  let
    val thy = Toplevel.theory_of st0;
    val trs = Outer_Syntax.parse_text thy (init_theory thy) Position.none text;
    val st = fold Toplevel.command_exception trs st0;
  in
    if Toplevel.is_proof st orelse Toplevel.is_skipped_proof st then error "Unfinished proof"
    else (Thm.consolidate_theory (Toplevel.theory_of st); st)
  end;

fun run_text st0 text () = ignore (run_state st0 text ());

fun median xs = nth (sort int_ord xs) (length xs div 2);


(* oracles *)

(*A theorem alone does not keep its theory alive, so it gets one that contains it.*)
fun oracle_names thy thms =
  Thm_Deps.all_oracles (map (Thm.transfer thy) thms) |> map (fn ((name, _), _) => name) |> sort_distinct string_ord;

fun new_facts st0 st =
  let
    fun global_facts s = Global_Theory.facts_of (Toplevel.theory_of s);
    fun local_facts s = Proof_Context.facts_of (Toplevel.context_of s);
    fun added f = Facts.dest_static false [f st0] (f st);
  in maps #2 (added global_facts @ added local_facts) end;

fun new_oracles st0 st = oracle_names (Toplevel.theory_of st) (new_facts st0 st);

(*Fails without a new fact, as its oracles would go unseen.*)
fun result_oracles st0 run () =
  let val st = run () in
    if null (new_facts st0 st) then error "No named result to check for oracles" else new_oracles st0 st
  end;

(*An edited text that ran to st. The original only runs if the edit's result has an oracle.*)
fun check_edit limit st0 original text st (result as (_, props)) =
  if text = original then result
  else
    (case timed limit (result_oracles st0 (K st)) of
      (Exn.Res [], _) => result
    | (Exn.Res names, _) =>
        (case #1 (timed limit (result_oracles st0 (run_state st0 original))) of
          Exn.Res old =>
            (case subtract (op =) old names of
              [] => result
            | new => ("fails", ("message", "the edit adds oracles: " ^ space_implode " " new) :: props))
        | res => (verdict res, ("message", "the original's oracles are unknown") :: props))
    | (res, _) => (verdict res, props @ failure res));


(* subgoals *)

fun apply_text text state =
  Proof.apply (#1 (parse_methods (Proof.theory_of state) text)) state |> Seq.the_result "";

fun nsubgoals state = Thm.nprems_of (#goal (Proof.goal state));

(*Restricted to the first subgoal, which it must close.*)
fun close_first text state () =
  let val n = nsubgoals state in
    if nsubgoals (apply_text ("(" ^ text ^ ")[1]") state) = n - 1 then ()
    else error "Subgoal not closed"
  end;

(*The index and time of the fastest closer. Each try gets only the best time so far, but at least
  1 ms, as a smaller limit is no limit at all.*)
fun fastest limit closers state =
  fold (fn (i, text) => fn best =>
    let
      val budget =
        (case best of SOME (_, t) => Time.min (limit, t) | NONE => limit)
        |> curry Time.max (Time.fromMilliseconds 1);
      val (res, t) = timed budget (close_first text state);
      val faster = (case best of SOME (_, b) => #elapsed t < b | NONE => true);
    in if verdict res = "closes" andalso faster then SOME (i, #elapsed t) else best end)
  (map_index I closers) NONE;


(* used rules *)

(*Like `by M1 M2`, but keeping the finished goal.*)
fun finish_by (m1, m2) state =
  Proof.proof (SOME m1) state |> Seq.the_result ""
  |> (case m2 of SOME m => Proof.apply_end m #> Seq.the_result "" | NONE => I)
  |> Proof.apply_end (Method.finish_text (NONE, true), Position.no_range) |> Seq.the_result ""
  |> Proof.goal |> #goal;

(*The shortest name that still means this fact here.*)
fun extern_fact ctxt name =
  let
    val space = Facts.space_of (Proof_Context.facts_of_fact ctxt name);
    val xname = Name_Space.extern ctxt space name;
  in if Name_Space.intern space xname = name then SOME xname else NONE end;

(*The named theorems the proof depends on, stopping at each; forked proofs are joined first.*)
fun used_rules st text () =
  let
    val state = Toplevel.proof_of st;
    val ctxt = Proof.context_of state;
    val thy = Proof_Context.theory_of ctxt;
    val goal = finish_by (parse_methods thy text) state;
    val _ = Thm.no_prems goal orelse error "Unfinished proof";

    val deps = Thm_Deps.thm_deps thy [Thm.close_derivation Position.none goal];
    val simps = map (#1 o #1) (Raw_Simplifier.dest_simps (simpset_of ctxt));
    val words = Token.explode (Thy_Header.get_keywords thy) Position.none text |> map Token.content_of;
    fun rule (name, i) =
      (case extern_fact ctxt name of
        SOME xname =>
          if member (op =) simps name orelse exists (member (op =) words) [name, xname]
          then SOME (xname ^ Thm_Name.print_suffix (name, i)) else NONE
      | NONE => NONE);
  in map_filter (rule o #2) deps end;



(** answers **)

fun output instance verdict props =
  Output.result ((Markup.instanceN, instance) :: ("verdict", verdict) :: props) [verdict];

fun ms name n = (name, string_of_int n);

(*Wall-clock ms; cpu and gc count the whole process, so they only mean something for a question
  asked alone.*)
fun times ({elapsed, cpu, gc}: Timing.timing) =
  map (fn (name, t) => ms name (Time.toMilliseconds t)) [("ms", elapsed), ("cpu", cpu), ("gc", gc)];

(*Pairs of runs, of A and B, close if every run closes.*)
fun all_close runs = forall (fn ((va, _), (vb, _)) => va = "closes" andalso vb = "closes") runs;

(*For each field, the median over the runs of A, then of B as field2.*)
fun pair_medians fields (runs: ((string * Timing.timing) * (string * Timing.timing)) list) =
  maps (fn (name, f) =>
    [ms name (median (map (Time.toMilliseconds o f o #2 o #1) runs)),
     ms (name ^ "2") (median (map (Time.toMilliseconds o f o #2 o #2) runs))]) fields;

(*The medians of a method's runs, and every run's ms, with index i.*)
fun run_fields i (runs: ('a * Timing.timing) list) =
  let
    val k = string_of_int i;
    fun med name f = ms (name ^ k) (median (map (Time.toMilliseconds o f o #2) runs));
    val each = space_implode "," (map (string_of_int o Time.toMilliseconds o #elapsed o #2) runs);
  in [med "ms" #elapsed, med "cpu" #cpu, med "gc" #gc, ("runs" ^ k, each)] end;

(*verdictI is the verdict of the first run that did not close; the medians count only if all did.*)
fun round_fields i runs =
  let val bad = filter (fn (res, _) => verdict res <> "closes") runs in
    ("verdict" ^ string_of_int i, (case bad of [] => "closes" | (res, _) :: _ => verdict res)) ::
    (if null bad then run_fields i runs else [])
  end;

(*Cancelled from outside, as when the overlay is removed or the heap runs out: answer
  "interrupted" with the time so far before passing the interrupt on.*)
fun interrupted instance start exn =
  (Thread_Attributes.uninterruptible_body (fn _ =>
    output instance "interrupted" (times (Timing.result start)));
   Exn.reraise exn);

fun register name check =
  Command.print_function name
    (fn {args = instance :: timeout_ms :: args, ...} =>
      SOME {delay = NONE, pri = 0, persistent = false, strict = false,
        print_fn = fn _ => fn st =>
          let
            val limit = Time.fromMilliseconds (the (Int.fromString timeout_ms));
            val start = Timing.start ();
            val (verdict, props) =
              (*Exn.result would pass interrupts on before we see them.*)
              (case Exn.capture (check limit args) st of
                Exn.Res res => res
              | Exn.Exn exn =>
                  if Exn.is_interrupt exn then interrupted instance start exn
                  else ("fails", [("message", Runtime.exn_message exn)]));
          in output instance verdict props end}
    | _ => NONE);

(*N runs of f, each within RUN_MS, up to the first that does not close; check gets the results, last first.
  runs is every run's ms. The overlay's own limit only guards all runs together.*)
fun repeat n run_ms f check =
  let
    val limit = Time.fromMilliseconds (the (Int.fromString run_ms));
    fun runs ms = ("runs", space_implode "," (map string_of_int (rev ms)));
    fun go k xs ms =
      let
        val (res, t) = timed limit f;
        val ms' = Time.toMilliseconds (#elapsed t) :: ms;
      in
        (case res of
          Exn.Res x => if k > 1 then go (k - 1) (x :: xs) ms' else check limit (x :: xs) ("closes", [runs ms'])
        | _ => (verdict res, runs ms' :: failure res))
      end;
  in go (the (Int.fromString n)) [] [] end;



(** print functions **)

(*linter_try METHODS: `by METHODS` on the goal.*)
val _ =
  register "linter_try" (fn limit => fn [text] => fn st =>
    let val (res, t) = timed limit (run_by st text) in (verdict res, times t @ failure res) end);

(*linter_runs N A B: lemma texts A and B N times each; ms, ms2, cpu, cpu2 are medians.*)
val _ =
  register "linter_runs" (fn limit => fn [n, a, b] => fn st =>
    let
      fun run text = timed limit (run_text st text) |> apfst verdict;

      (*The second of a pair runs faster, so the order alternates.*)
      fun pair i = if i mod 2 = 1 then (run a, run b) else swap (run b, run a);
      val runs = map pair (1 upto the (Int.fromString n));
    in
      (if all_close runs then "closes" else "fails", pair_medians [("ms", #elapsed), ("cpu", #cpu)] runs)
    end);

(*linter_times N M...: each `by M` N times, one after another; msI, cpuI, gcI are the medians and
  runsI every run's ms, for the methods that always close.*)
val _ =
  register "linter_times" (fn limit => fn n :: methods => fn st =>
    let
      fun run text = timed limit (run_by st text);
      fun medians (i, text) =
        let val runs = map (fn _ => run text) (1 upto the (Int.fromString n)) in
          if forall (fn (res, _) => verdict res = "closes") runs then run_fields i runs else []
        end;
    in ("closes", maps medians (map_index I methods)) end);

(*linter_run TEXT ORIGINAL: an edited copy of the lemma, from the state before it. It fails if it
  depends on an oracle that the original does not.*)
val _ =
  register "linter_run" (fn limit => fn [text, original] => fn st =>
    let val (res, t) = timed limit (run_state st text) in
      (case res of
        Exn.Res st' => check_edit limit st original text st' ("closes", ("oracles", "checked") :: times t)
      | _ => (verdict res, times t @ failure res))
    end);

(*linter_subgoals M C...: `apply M`, then each C on each subgoal alone; subI is the index of the
  fastest C and msI its time, for the subgoals some C closes; ms is the time of the whole search.*)
val _ =
  register "linter_subgoals" (fn limit => fn first :: closers => fn st =>
    let
      val start = Timing.start ();
      fun subgoal after i =
        (case fastest limit closers (Proof.prefer i after) of
          SOME (j, t) => [("sub" ^ string_of_int i, string_of_int j), ms ("ms" ^ string_of_int i) (Time.toMilliseconds t)]
        | NONE => []);
    in
      (case timed limit (fn () => apply_text first (Toplevel.proof_of st)) of
        (Exn.Res after, _) =>
          let
            val n = nsubgoals after;
            val found = maps (subgoal after) (1 upto n);
          in ("closes", ms "n" n :: found @ times (Timing.result start)) end
      | (res, t) => (verdict res, times t @ failure res))
    end);

(*linter_used_rules M: `by M`; rules are the simp rules and the facts named in M that its proof
  used, as names that parse here; subgoals counts the goals before it.*)
val _ =
  register "linter_used_rules" (fn limit => fn [text] => fn st =>
    (case timed limit (used_rules st text) of
      (Exn.Res rules, t) =>
        ("closes",
          [("rules", space_implode " " rules), ms "subgoals" (nsubgoals (Toplevel.proof_of st))] @ times t)
    | (res, t) => (verdict res, times t @ failure res)));

end;
