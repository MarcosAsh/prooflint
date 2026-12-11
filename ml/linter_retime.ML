(*  Title:      isabelle_linter/ml/linter_retime.ML

Print functions for linter_retime.
*)

structure Linter_Retime =
struct

open Linter_Query;

(*`by M` with and without simproc NAME, as `using [[simproc del: NAME]]` would: one untimed run
  first, which forces lazy facts, then N rounds of both in alternating order.*)
fun simproc_rounds limit_ms n name text st =
  let
    val pre = Toplevel.proof_of st;
    val proc = #2 (Simplifier.check_simproc (Proof.context_of pre) (name, Position.none));
    val without = Proof.map_context (Raw_Simplifier.del_proc proc) pre;
    val limit = Time.fromMilliseconds limit_ms;
    fun run state = timed limit (run_on state text);
    val _ = run pre;
    fun round i = if i mod 2 = 1 then (run pre, run without) else swap (run without, run pre);
  in map round (1 upto n) end;

(*linter_times_without N RUN_MS NAME M: the fields of round_fields, 0 with simproc NAME and 1
  without; RUN_MS limits each run.*)
val _ =
  register "linter_times_without" (fn _ => fn [n, run_ms, name, text] => fn st =>
    let
      val rounds = simproc_rounds (the (Int.fromString run_ms)) (the (Int.fromString n)) name text st;
    in ("closes", round_fields 0 (map #1 rounds) @ round_fields 1 (map #2 rounds)) end);

(*linter_profile M: `by M` once under Poly/ML's time profiler for this thread. The profile is a
  tracing message on the command, so ask it alone.*)
val _ =
  register "linter_profile" (fn limit => fn [text] => fn st =>
    let val (res, t) = timed limit (fn () => ML_Profiling.profile "time_thread" (run_by st text) ())
    in (verdict res, times t) end);

end;
