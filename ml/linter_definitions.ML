(*  Title:      isabelle_linter/ml/linter_definitions.ML

Print function for the definition lints.
*)

structure Linter_Definitions =
struct

open Linter_Query;

(* names a definition adds *)

fun spaces st =
  let
    val ctxt = Toplevel.context_of st;
    val thy = Proof_Context.theory_of ctxt;
  in
    [Facts.space_of (Global_Theory.facts_of thy), Facts.space_of (Proof_Context.facts_of ctxt),
     Consts.space_of (Sign.consts_of thy)]
  end;

(*The names of space that space0 lacks.*)
fun new_names space0 space = filter_out (Symtab.defined (Symtab.make_set (Name_Space.get_names space0)))
  (Name_Space.get_names space);

(*The names of st_a that st_b lacks, as st_a's context writes them.*)
fun missing st_a st_b =
  let val ctxt = Toplevel.context_of st_a in
    maps (fn (a, b) => map (Name_Space.extern ctxt a) (new_names b a)) (spaces st_a ~~ spaces st_b)
    |> distinct (op =)
  end;

fun fact_tables st =
  let val ctxt = Toplevel.context_of st
  in [Global_Theory.facts_of (Proof_Context.theory_of ctxt), Proof_Context.facts_of ctxt] end;

fun props st facts name =
  Facts.lookup (Context.Proof (Toplevel.context_of st)) facts name |> Option.map (map Thm.prop_of o #thms);

(*The facts of st_a, new since st0, whose theorems differ in st_b, or are the same in another order.*)
fun changed st0 st_a st_b =
  let
    val ctxt = Toplevel.context_of st_a;
    fun compare (fa, fb) name =
      (case (props st_a fa name, props st_b fb name) of
        (SOME ts, SOME us) =>
          if eq_list (op aconv) (ts, us) then NONE
          else SOME ((if eq_set (op aconv) (ts, us) then "reordered" else "differ"),
            Facts.extern ctxt fa name)
      | _ => NONE);
    fun table ((f0, fa), fb) =
      map_filter (compare (fa, fb)) (new_names (Facts.space_of f0) (Facts.space_of fa));
    val found = maps table (fact_tables st0 ~~ fact_tables st_a ~~ fact_tables st_b);
    fun names kind = distinct (op =) (map #2 (filter (fn (k, _) => k = kind) found));
  in (names "differ", names "reordered") end;



(** print functions **)

(*What the original makes and an edit that ran to st does not: the names that are missing, and the
  facts that differ or are reordered. The edit may not add oracles.*)
fun compare_edit limit st0 original text st (result as (_, props)) =
  if text = original then result
  else
    let
      fun compare st_a =
        let val (differ, reordered) = changed st0 st_a st in
          (subtract (op =) (new_oracles st0 st_a) (new_oracles st0 st),
           [("missing", missing st_a st), ("differ", differ), ("reordered", reordered)])
        end;
    in
      (case #1 (timed limit (fn () => compare (run_state st0 original ()))) of
        Exn.Res ([], fields) => ("closes", map (apsnd (space_implode " ")) fields @ props)
      | Exn.Res (names, _) =>
          ("fails", ("message", "the edit adds oracles: " ^ space_implode " " names) :: props)
      | res => (verdict res, props @ failure res))
    end;

(*linter_definition_runs N RUN_MS TEXT ORIGINAL: an edited copy of the definition, as repeat runs it.*)
val _ =
  register "linter_definition_runs" (fn _ => fn [n, run_ms, text, original] => fn st =>
    repeat n run_ms (run_state st text) (fn limit => compare_edit limit st original text o hd));

end;
