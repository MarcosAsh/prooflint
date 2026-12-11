(*  Title:      isabelle_linter/ml/linter_collect.ML

Print function for linter_collect.
*)

structure Linter_Collect =
struct

open Linter_Query;

(* goal features *)

fun depth (t $ u) = Int.max (depth t, depth u) + 1
  | depth (Abs (_, _, t)) = depth t + 1
  | depth _ = 0;

fun concl t =
  (case Logic.strip_assums_concl t of
    Const ("HOL.Trueprop", _) $ u => u
  | u => u);

fun head t =
  (case Term.head_of (concl t) of
    Const (c, _) => c
  | Free _ => "free"
  | Var _ => "var"
  | _ => "other");

(*These are in every goal, so they say nothing.*)
val noise = ["Pure.all", "Pure.imp", "HOL.Trueprop", "prop"];

fun consts t = subtract (op =) noise (Term.add_const_names t []);
fun tycons t =
  subtract (op =) noise (Term.fold_types (Term.fold_subtypes (fn Type (c, _) => insert (op =) c | _ => I)) t []);

fun local_facts ctxt =
  Facts.dest_static false [Global_Theory.facts_of (Proof_Context.theory_of ctxt)]
    (Proof_Context.facts_of ctxt);

fun count name xs = (name, string_of_int (length xs));
fun names name xs = (name, space_implode " " (sort_strings xs));

fun subgoal_features ctxt facts goal t =
  [count "subgoals" (Thm.prems_of goal),
   ("size", string_of_int (Term.size_of_term t)),
   ("depth", string_of_int (depth t)),
   ("head", head t),
   names "consts" (consts t),
   names "types" (tycons t),
   count "params" (Logic.strip_params t),
   count "prems" (Logic.strip_assums_hyp t),
   count "chained" facts,
   count "local_facts" (local_facts ctxt),
   ("goal", Pretty.pure_string_of (Syntax.pretty_term ctxt t))];

(*The first subgoal, with the goal as text so that features can be computed again later.*)
fun goal_features state =
  let val {context = ctxt, facts, goal} = Proof.goal state in
    (case Thm.prems_of goal of
      [] => [count "subgoals" []]
    | t :: _ => subgoal_features ctxt facts goal t)
  end;



(** print functions **)

(*linter_goal: the features of the goal, for learning which methods close it.*)
val _ =
  register "linter_goal" (fn _ => fn [] => fn st => ("goal", goal_features (Toplevel.proof_of st)));

end;
