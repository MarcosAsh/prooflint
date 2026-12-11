(*  Title:      isabelle_linter/ml/linter_faster_step.ML

Print functions for faster_step.
*)

structure Linter_Faster_Step =
struct

open Linter_Query;

(*linter_time N A B: `by A` and `by B` N times each; ms, ms2, cpu, cpu2, gc, gc2 are medians.*)
val _ =
  register "linter_time" (fn limit => fn [n, a, b] => fn st =>
    let
      fun run text = timed limit (run_by st text) |> apfst verdict;
      val runs = map (fn _ => (run a, run b)) (1 upto the (Int.fromString n));
    in
      (if all_close runs then "closes" else "fails",
        pair_medians [("ms", #elapsed), ("cpu", #cpu), ("gc", #gc)] runs)
    end);

(*linter_subgoal M I C: `apply M`, then C on subgoal I alone, which it must close.*)
val _ =
  register "linter_subgoal" (fn limit => fn [first, i, text] => fn st =>
    let
      val after = apply_text first (Toplevel.proof_of st);
      val (res, t) = timed limit (close_first text (Proof.prefer (the (Int.fromString i)) after));
    in (verdict res, times t @ failure res) end);

end;
