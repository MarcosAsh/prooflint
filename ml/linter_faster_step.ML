(*  Title:      isabelle_linter/ml/linter_faster_step.ML

Print functions for faster_step.
*)

structure Linter_Faster_Step =
struct

open Linter_Query;

(*The digest ignores the names of bound variables and beta-eta conversion.*)
fun goal_digest state =
  let
    fun unnamed (Abs (_, T, t)) = Abs ("", T, unnamed t)
      | unnamed (t $ u) = unnamed t $ unnamed u
      | unnamed t = t;
    val goal = #goal (Proof.raw_goal state);
  in
    if null (Thm.tpairs_of goal) then
      Thm.prop_of goal |> Envir.beta_eta_contract |> unnamed
      |> Term_XML.Encode.term_raw |> YXML.string_of_body |> SHA1.digest |> Message_Digest.rep
    else error "Unsolved unification constraints"
  end;

fun parse_method state text =
  (case parse_methods (Proof.theory_of state) text of
    (method, NONE) => method
  | _ => error ("More than one method: " ^ quote text));

fun run_apply state text = Proof.apply (parse_method state text) state |> Seq.the_result "";

fun run_qed state text =
  let val method = (SOME (parse_method state text), true) in
    if can (Proof.assert_bottom true) state then ignore (Proof.global_qed method state)
    else ignore (Proof.local_qed method state)
  end;

(*The state that an `apply` leaves; the other steps finish their goal.*)
fun run_step "by" st text () = (run_by st text (); NONE)
  | run_step "apply" st text () = SOME (run_apply (Toplevel.proof_of st) text)
  | run_step "qed" st text () = (run_qed (Toplevel.proof_of st) text; NONE)
  | run_step kind _ _ () = error ("Unknown step " ^ quote kind);

(*All runs of an `apply` must leave the same goal, the expected one unless that is empty.*)
fun check_goal limit expected states (result as (v, fields)) =
  if null states then result
  else
    (case #1 (timed limit (fn () => distinct (op =) (map goal_digest states))) of
      Exn.Res goals =>
        if length goals = 1 andalso (expected = "" orelse goals = [expected])
        then (v, ("goal", hd goals) :: fields)
        else ("fails", ("message", "leaves other subgoals") :: fields)
    | res => (verdict res, fields @ failure res));

(*linter_try_open KIND M G: `KIND M`, where KIND is apply or qed; goal is the digest of what an
  `apply` leaves, which must be G unless G is empty.*)
val _ =
  register "linter_try_open" (fn limit => fn [kind, text, expected] => fn st =>
    let val (res, t) = timed limit (run_step kind st text) in
      (case res of
        Exn.Res state => check_goal limit expected (the_list state) ("closes", times t)
      | _ => (verdict res, times t @ failure res))
    end);

(*linter_time N KIND A B: `KIND A` and `KIND B` N times each, where KIND is by, apply or qed;
  ms, ms2, cpu, cpu2, gc, gc2 are medians.*)
val _ =
  register "linter_time" (fn limit => fn [n, kind, a, b] => fn st =>
    let
      fun run text = timed limit (run_step kind st text);
      val runs = map (fn _ => (run a, run b)) (1 upto the (Int.fromString n));
      val verdicts = map (apply2 (apfst verdict)) runs;
      val medians = pair_medians [("ms", #elapsed), ("cpu", #cpu), ("gc", #gc)] verdicts;
      fun left (Exn.Res state, _) = the_list state
        | left _ = [];
    in
      if all_close verdicts
      then check_goal limit "" (maps (fn (x, y) => left x @ left y) runs) ("closes", medians)
      else ("fails", medians)
    end);

(*linter_subgoal M I C: `apply M`, then C on subgoal I alone, which it must close.*)
val _ =
  register "linter_subgoal" (fn limit => fn [first, i, text] => fn st =>
    let
      val after = apply_text first (Toplevel.proof_of st);
      val (res, t) = timed limit (close_first text (Proof.prefer (the (Int.fromString i)) after));
    in (verdict res, times t @ failure res) end);

end;
