/-
Goals that show contradictory hypotheses, or a predicate that is constant.
-/
import Xlint.Run

open Lean Elab

namespace Xlint

/-- In `h : A ⊢ False` the last binder is what the theorem refutes, so it is no premise. -/
def premises (xs : Array Expr) (body : Expr) : Array Expr :=
  if body.isConstOf ``False then xs.pop else xs

/-- `vacuous` for a theorem with hypotheses; `always` and `never` for a `Prop` or `Bool` function. -/
def probesOf (isTheorem : Bool) (c : ConstantInfo) : MetaM (Array String) :=
  Meta.forallTelescope c.type fun xs body => do
    if isTheorem then
      let hyps ← (premises xs body).filterM fun x => do Meta.isProp (← Meta.inferType x)
      return if hyps.isEmpty then #[] else #["vacuous"]
    if !xs.isEmpty && (body.isProp || body.isConstOf ``Bool) then return #["always", "never"]
    return #[]

/-- `vacuous`: the hypotheses imply `False`. `always`, `never`: the unfolded predicate holds for
every input, or for none. -/
def probeGoal (claim : String) (c : ConstantInfo) : MetaM Expr :=
  Meta.forallTelescope c.type fun xs body => do
    if claim == "vacuous" then return ← Meta.mkForallFVars (premises xs body) (mkConst ``False)
    let app := mkAppN (mkConst c.name (c.levelParams.map Level.param)) xs
    let app := (← Meta.unfoldDefinition? app).getD app
    let holds ← if body.isProp then pure app else Meta.mkEq app (mkConst ``Bool.true)
    Meta.mkForallFVars xs (if claim == "always" then holds else mkNot holds)

def probesFor (env : Environment) (scope : Command.Scope) (const : Name) (isTheorem : Bool) : IO (Array String) := do
  let some c := env.find? const | return #[]
  try runMeta env scope none (probesOf isTheorem c) catch _ => return #[]

/-- Run `tactic` on the goal of a probe. `closes` means the claim holds. -/
def probeOnce (l : Loaded) (claim tactic : String) (timeoutMs : Nat) : IO (String × Nat × String) := do
  let (some env, some before) := (l.after, l.before) | return ("error", 0, "no environment")
  let some c := env.find? l.const | return ("error", 0, "no constant")
  let .ok stx := Parser.runParserCategory env `tactic tactic | return ("fails", 0, "does not parse")
  let run : MetaM (String × String) := do
    let goal ← Meta.mkFreshExprMVar (← probeGoal claim c)
    let left ← (Term.withSynthesize (Tactic.run goal.mvarId! (Tactic.evalTactic stx))).run'
    let proof ← instantiateMVars goal
    if (← getThe Core.State).messages.hasErrors || proof.hasSorry then return ("fails", "")
    if left.isEmpty && !proof.hasExprMVar then return ("closes", "")
    return ("open", "")
  let (late, ms, result) ← timed timeoutMs fun cancel => runMeta env before.scopes.head! (some cancel) run
  if late then return ("timeout", ms, "")
  match result with
  | .ok (verdict, message) => return (verdict, ms, message)
  | .error e => return ("fails", ms, toString e)

end Xlint
