/-
The Lean server of xlint. It reads one JSON request per line and writes one response per line.
The state before each theorem is kept, so a theorem can be checked again alone with edited text.
-/
import Xlint.Load

open Lean Elab

namespace Xlint

def answer (state : State) (question : Json) : IO Json := do
  let key := (question.getObjValAs? String "key").toOption.getD ""
  let reply (verdict : String) (ms : Array Nat) (message : String) : Json :=
    Json.mkObj [("response", "answer"), ("answer", Json.mkObj
      [("key", key), ("verdict", verdict), ("ms", toJson ms), ("message", message)])]
  let decl := (question.getObjValAs? String "decl").toOption.getD ""
  let some l := state.loaded.find? (·.decl.key == decl) | return reply "error" #[] s!"no declaration {decl}"
  let timeout := (question.getObjValAs? Nat "timeout_ms").toOption.getD 30000
  let runs := (question.getObjValAs? Nat "runs").toOption.getD 1
  let what := (question.getObjValAs? String "do").toOption.getD ""
  let goal? := (question.getObjValAs? Nat "step").toOption.bind (l.goals[·]?)
  let once : IO (String × Nat × String) :=
    match what, goal? with
    | "run", _ => do runOnce state l (← IO.ofExcept (question.getObjValAs? (Array Edit) "edits")) timeout
    | "probe", _ => do
      probeOnce l (← IO.ofExcept (question.getObjValAs? String "claim")) (← IO.ofExcept (question.getObjValAs? String "tactic")) timeout
    | "step", some (ctx, ti) => do
      let text ← IO.ofExcept (question.getObjValAs? String "text")
      let (verdict, ms, messages) ← tacticOnce ctx ti text timeout
      return (verdict, ms, if verdict == "closes" then "" else " ".intercalate messages.toList)
    | _, _ => return ("error", 0, s!"cannot {what}")
  if what == "suggest" || what == "narrow" then
    let index := (question.getObjValAs? Nat (if what == "narrow" then "call" else "step")).toOption.getD 0
    let (goals, texts) := if what == "narrow" then (l.simpGoals, l.decl.simps) else (l.goals, l.decl.steps)
    let (some (ctx, ti), some step) := (goals[index]?, texts[index]?) | return reply "error" #[] "no such step"
    let (ms, found) ← suggest ctx ti step.text timeout (mayLeaveGoals := what == "narrow")
    return Json.mkObj [("response", "answer"), ("answer", Json.mkObj
      [("key", key), ("verdict", "closes"), ("ms", toJson #[ms]), ("message", ""),
        ("suggestions", toJson found)])]
  if what == "stats" then
    let (verdict, ms, rules) ← ruleStats state l timeout
    return Json.mkObj [("response", "answer"), ("answer", Json.mkObj
      [("key", key), ("verdict", verdict), ("ms", toJson #[ms]), ("message", ""), ("rules", toJson rules)])]
  let mut times := #[]
  for _ in [0:max runs 1] do
    let (verdict, ms, message) ← once
    if verdict != "closes" then return reply verdict #[ms] message
    times := times.push ms
  return reply "closes" times ""

def respond (state : IO.Ref State) (request : Json) : IO Json := do
  match (request.getObjValAs? String "request").toOption with
  | some "hello" =>
    return Json.mkObj [("response", "hello"), ("hello", Json.mkObj
      [("prover", "lean"), ("version", Lean.versionString), ("closers", toJson (#[] : Array String))])]
  | some "load" =>
    let file ← IO.ofExcept (request.getObjValAs? String "file")
    state.set (← load (← state.get).options file)
    let loaded ← state.get
    return Json.mkObj [("response", "loaded"), ("decls", toJson (loaded.loaded.map (·.decl))),
      ("diagnostics", toJson loaded.diagnostics), ("commands", toJson loaded.commands)]
  | some "ask" =>
    answer (← state.get) (← IO.ofExcept (request.getObjVal? "question"))
  | _ => return Json.mkObj [("response", "error"), ("message", "unknown request")]

partial def serve (state : IO.Ref State) : IO Unit := do
  let stdin ← IO.getStdin
  let stdout ← IO.getStdout
  let line ← stdin.getLine
  if line.isEmpty then return
  let response ←
    try respond state (← IO.ofExcept (Json.parse line))
    catch e => pure (Json.mkObj [("response", "error"), ("message", toString e)])
  stdout.putStrLn response.compress
  stdout.flush
  serve state

/-- Read `-Dname=value` arguments as `lean` does. -/
def parseOptions (args : List String) : IO Options :=
  args.foldlM (init := {}) fun options arg => do
    let key :: value :: rest := arg.splitOn "=" | throw <| .userError s!"expected -Dname=value, got {arg}"
    unless key.startsWith "-D" do throw <| .userError s!"expected -Dname=value, got {arg}"
    let name := (String.ofList (key.toList.drop 2)).toName
    let some decl := (← getOptionDecls).find? name | throw <| .userError s!"unknown option {name}"
    Language.Lean.setOption options decl name ("=".intercalate (value :: rest))

end Xlint

def main (args : List String) : IO Unit := do
  Lean.initSearchPath (← Lean.findSysroot)
  unsafe Lean.enableInitializersExecution
  Xlint.serve (← IO.mkRef { options := ← Xlint.parseOptions args })
