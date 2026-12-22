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

(*For edit i: okI, msI, then the names missingI that the original makes and it does not, and
  the facts that differI or are reorderedI; or the messageI of its failure.*)
fun compare_run limit st st_a (i, text) =
  let
    val (res, t) = timed limit (run_state st text);
    val k = string_of_int i;
    val time = ms ("ms" ^ k) (Time.toMilliseconds (#elapsed t));
  in
    (case res of
      Exn.Res st_b =>
        (case #1 (timed limit (fn () =>
            subtract (op =) (new_oracles st st_a) (new_oracles st st_b))) of
          Exn.Res [] =>
            let val (differ, reordered) = changed st st_a st_b in
              [("ok" ^ k, "closes"), time, ("missing" ^ k, space_implode " " (missing st_a st_b)),
               ("differ" ^ k, space_implode " " differ), ("reordered" ^ k, space_implode " " reordered)]
            end
        | Exn.Res _ => [("ok" ^ k, "fails"), time, ("message" ^ k, "the edit adds oracles")]
        | res => [("ok" ^ k, verdict res), time, ("message" ^ k, "the edit's oracles are unknown")])
    | Exn.Exn exn => [("ok" ^ k, verdict res), time, ("message" ^ k, Runtime.exn_message exn)])
  end;

(*linter_names A B...: the definition A, then each edit Bi, counted from 1, from the state before it.*)
val _ =
  register "linter_names" (fn limit => fn a :: bs => fn st =>
    let val (res, t) = timed limit (run_state st a) in
      (case res of
        Exn.Res st_a => ("closes", ("oracles", "checked") :: times t @ maps (compare_run limit st st_a) (map_index (apfst (curry op + 1)) bs))
      | Exn.Exn _ => (verdict res, times t))
    end);

end;
