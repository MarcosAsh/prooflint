/-
Elaborate commands and tactics again, under a time limit.
-/
import Xlint.Steps

open Lean Elab

namespace Xlint

/-- A check fails on an error, and on `sorry`, which is only a warning. -/
def failure? (messages : MessageLog) : IO (Option String) := do
  for message in messages.toList do
    let text ← message.data.toString
    if message.severity matches .error then return some text
    if text.contains "sorry" then return some text
  return none

/-- Parse and elaborate the next command of `inputCtx`. -/
def step (inputCtx : Parser.InputContext) (state : Command.State) (parser : Parser.ModuleParserState)
    (cancel : Option IO.CancelToken := none) : IO (Syntax × Command.State × Parser.ModuleParserState) := do
  let scope := state.scopes.head!
  let pmctx := { env := state.env, options := scope.opts, currNamespace := scope.currNamespace, openDecls := scope.openDecls }
  let (stx, parser', messages) := Parser.parseCommand inputCtx pmctx parser {}
  let context : Command.Context :=
    { cmdPos := parser.pos, fileName := inputCtx.fileName, fileMap := inputCtx.fileMap, snap? := none, cancelTk? := cancel }
  let run := ((Command.elabCommandTopLevel stx).run context).run { state with messages }
  match ← (EIO.toIO' run) with
  | .ok (_, state') => return (stx, state', parser')
  | .error e => throw <| IO.userError (← e.toMessageData.toString)

/-- Check a whole file's text. Returns its first error. -/
def checkFile (options : Options) (file source : String) (cancel : IO.CancelToken) : IO (Option String) := do
  unsafe Lean.enableInitializersExecution
  let inputCtx := Parser.mkInputContext source file
  let (header, parser, messages) ← Parser.parseHeader inputCtx
  let (env, messages) ← processHeader header options messages inputCtx
  if let some error ← failure? messages then return some error
  let mut state := Command.mkState env {} options
  let mut parser := parser
  repeat
    let (stx, state', parser') ← step inputCtx state parser (some cancel)
    for message in state'.messages.toList do
      if message.severity matches .error then return some (← message.data.toString)
    state := { state' with messages := {}, infoState := { enabled := false } }
    parser := parser'
    if Parser.isTerminalCommand stx then break
  return none

/-- Run `x` in `env`, with the namespace and options of `scope`. -/
def runMeta (env : Environment) (scope : Command.Scope) (cancel : Option IO.CancelToken) (x : MetaM α) : IO α := do
  let core : CoreM α := (·.1) <$> x.run {} {}
  let (result, _) ← (withOptions (fun _ => scope.opts) core).toIO
    { currNamespace := scope.currNamespace, openDecls := scope.openDecls, fileName := "<xlint>", fileMap := default,
      cancelTk? := cancel }
    { env := env.setExporting false }
  return result

def applyEdits (text : String) (range : Range) (edits : Array Edit) : String := Id.run do
  let sorted := edits.qsort (·.range.start > ·.range.start)
  let mut stop := range.stop
  let mut out := ""
  for edit in sorted do
    out := edit.text ++ sub text edit.range.stop stop ++ out
    stop := edit.range.start
  return sub text range.start stop ++ out

/-- Run `x` with a token that is set after `timeoutMs`. Returns whether it was set, and the ms. -/
def timed (timeoutMs : Nat) (x : IO.CancelToken → IO α) : IO (Bool × Nat × Except IO.Error α) := do
  let cancel ← IO.CancelToken.new
  let finished ← IO.mkRef false
  let _timer ← IO.asTask (prio := .dedicated) do
    let mut waited := 0
    while waited < timeoutMs && !(← finished.get) do
      IO.sleep 5
      waited := waited + 5
    unless ← finished.get do cancel.set
  let start ← IO.monoMsNow
  let result ← (x cancel).toBaseIO
  let ms := (← IO.monoMsNow) - start
  finished.set true
  return (← cancel.isSet, ms, result)

/-- Check the theorem once with the edits. Returns the verdict and the wall-clock ms. -/
def runOnce (state : State) (l : Loaded) (edits : Array Edit) (timeoutMs : Nat) : IO (String × Nat × String) := do
  let source := applyEdits state.text l.decl.range edits
  let some before := l.before
    | let (late, ms, result) ← timed timeoutMs (checkFile state.options state.file source)
      if late then return ("timeout", ms, "")
      match result with
      | .ok none => return ("closes", ms, "")
      | .ok (some error) => return ("fails", ms, error)
      | .error e => return ("fails", ms, toString e)
  let inputCtx := Parser.mkInputContext source state.file
  let (late, ms, result) ← timed timeoutMs fun cancel =>
    step inputCtx { before with messages := {} } {} (some cancel)
  if late then return ("timeout", ms, "")
  match result with
  | .error e => return ("fails", ms, toString e)
  | .ok (_, after, parser) =>
    if !blank (sub source parser.pos.byteIdx source.utf8ByteSize) then
      return ("fails", ms, "the edited text is more than one command")
    match ← failure? after.messages with
    | some message => return ("fails", ms, message)
    | none => return ("closes", ms, "")

/-- The rules under "tried theorems" in simp's diagnostics, as `name ↦ tried, succeeded: used`. -/
def triedRules (message : String) : Array Rule := Id.run do
  let mut found := #[]
  let mut tried := false
  for line in message.splitOn "\n" do
    if line.contains "theorems" && line.trimAsciiEnd.toString.endsWith ":" then
      tried := (line.splitOn "[simp] tried theorems").length == 2
    else if tried then
      if let [head, counts] := line.splitOn " ↦ " then
        let name := (head.splitOn "[simp] ").getLast!
        let number (s : String) : Nat := (s.takeWhile Char.isDigit).toString.toNat!
        let used := match counts.splitOn "succeeded: " with
          | [_, n] => number n
          | _ => 0
        found := found.push { name, tried := number counts, used }
  return found

/-- Check the theorem as written with simp's diagnostics on, and add up its counts per rule. -/
def ruleStats (state : State) (l : Loaded) (timeoutMs : Nat) : IO (String × Nat × Array Rule) := do
  let some before := l.before | return ("error", 0, #[])
  let counting (scope : Command.Scope) : Command.Scope :=
    { scope with opts := pp.fullNames.set (diagnostics.threshold.set (diagnostics.set scope.opts true) 0) true }
  let scopes := match before.scopes with
    | scope :: rest => counting scope :: rest
    | [] => []
  let source := sub state.text l.decl.range.start l.decl.range.stop
  let inputCtx := Parser.mkInputContext source state.file
  let (late, ms, result) ← timed timeoutMs fun cancel =>
    step inputCtx { before with messages := {}, scopes } {} (some cancel)
  if late then return ("timeout", ms, #[])
  let .ok (_, after, _) := result | return ("fails", ms, #[])
  let mut totals : Std.HashMap String Rule := {}
  for message in after.messages.toList do
    for rule in triedRules (← message.data.toString) do
      let sum := match totals[rule.name]? with
        | some r => { r with tried := r.tried + rule.tried, used := r.used + rule.used }
        | none => rule
      totals := totals.insert rule.name sum
  let verdict := if (← failure? after.messages).isNone then "closes" else "fails"
  return (verdict, ms, totals.toArray.map (·.2) |>.qsort (·.name < ·.name))

/-- Run `tactic` on the goal before a step. Returns the ms, the messages it wrote and the verdict,
which is `open` if goals are left. -/
def tacticOnce (ctx : ContextInfo) (ti : TacticInfo) (tactic : String) (timeoutMs : Nat) :
    IO (String × Nat × Array String) := do
  let .ok stx := Parser.runParserCategory ctx.env `tactic tactic | return ("fails", 0, #["does not parse"])
  let some goal := ti.goalsBefore.head? | return ("fails", 0, #["no goal"])
  let run : MetaM (String × Array String) := do
    let left ← (Term.withSynthesize (Tactic.run goal (Tactic.evalTactic stx))).run'
    let proof ← instantiateMVars (mkMVar goal)
    let messages := (← getThe Core.State).messages
    let texts ← messages.toList.toArray.mapM (·.data.toString)
    let verdict :=
      if messages.hasErrors || proof.hasSorry then "fails"
      else if left.isEmpty && !proof.hasExprMVar then "closes"
      else "open"
    return (verdict, texts)
  let core (cancel : IO.CancelToken) : IO (String × Array String) := do
    let x : CoreM (String × Array String) := (·.1) <$> run.run { lctx := {} } { mctx := ti.mctxBefore }
    let (result, _) ← (withOptions (fun _ => ctx.options) x).toIO
      { currNamespace := ctx.currNamespace, openDecls := ctx.openDecls, fileName := "<xlint>", fileMap := default,
        cancelTk? := some cancel }
      { env := ctx.env.setExporting false, ngen := ctx.ngen }
    return result
  let (late, ms, result) ← timed timeoutMs core
  if late then return ("timeout", ms, #[])
  match result with
  | .error e => return ("fails", ms, #[toString e])
  | .ok (verdict, messages) => return (verdict, ms, messages)

/-- The tactics Lean itself proposes for a step, from the `Try this` messages of `simp?`. -/
def suggest (ctx : ContextInfo) (ti : TacticInfo) (text : String) (timeoutMs : Nat) (mayLeaveGoals := false) :
    IO (Nat × Array String) := do
  let some asked := asking text | return (0, #[])
  let (verdict, ms, messages) ← tacticOnce ctx ti asked timeoutMs
  unless verdict == "closes" || (mayLeaveGoals && verdict == "open") do return (ms, #[])
  let mut found := #[]
  for message in messages do
    if let [_, proposal] := message.splitOn "Try this:" then
      let proposal := (proposal.splitOn "[apply]").getLast!
      let words := (proposal.split Char.isWhitespace).toList.map toString |>.filter (· != "")
      found := found.push (" ".intercalate words)
  return (ms, found)

end Xlint
