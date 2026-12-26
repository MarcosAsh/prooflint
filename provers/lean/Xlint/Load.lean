/-
Read a file, and keep the state before each of its declarations.
-/
import Xlint.Commands
import Xlint.Pieces
import Xlint.Probes

open Lean Elab

namespace Xlint

/-- The imports as one declaration, each import line a piece. A plain import of a `module` file
is private, so the file alone shows whether it can go. -/
def imports (file text : String) (stop : Nat) : Loaded := Id.run do
  let lines := (sub text 0 stop).splitOn "\n"
  let isModule := lines.any (·.trimAscii.toString == "module")
  let mut pieces := #[]
  let mut start := 0
  let mut number := 1
  for line in lines do
    let next := start + line.utf8ByteSize + 1
    let words := (line.splitOn " ").filter (· != "")
    if words.contains "import" && (words.head? == some "import" || words.head? == some "public" || words.head? == some "meta") then
      let own := isModule && words.head? != some "public"
      pieces := pieces.push
        { kind := if own then "import" else "public import", text := line, range := { start, stop := min next text.utf8ByteSize },
          line := number : Piece }
    start := next
    number := number + 1
  let decl : Decl :=
    { key := s!"{file}:imports", name := "imports", kind := "imports", range := { start := 0, stop := text.utf8ByteSize },
      line := 1, ok := true, steps := #[], simps := #[], pieces }
  return { decl, before := none, goals := #[] }

def constantOf (env : Environment) (scope : Command.Scope) (stx : Syntax) : Name := Id.run do
  let some id := declName stx | return .anonymous
  let found := ResolveName.resolveGlobalName env scope.opts scope.currNamespace scope.openDecls id.toName
  return (found.findSome? fun (n, fields) => if fields.isEmpty && env.contains n then some n else none).getD .anonymous

def load (options : Options) (file : String) : IO State := do
  let text ← IO.FS.readFile file
  let inputCtx := Parser.mkInputContext text file
  let (header, parser, messages) ← Parser.parseHeader inputCtx
  let (env, messages) ← processHeader header options messages inputCtx
  if messages.hasErrors then
    let errors ← messages.toList.mapM (·.data.toString)
    throw <| IO.userError s!"{file}: cannot process the imports: {" ".intercalate errors}"
  let mut state := Command.mkState env {} options
  let mut parser := parser
  let mut loaded := #[imports file text parser.pos.byteIdx]
  let mut known : Option (Array String) := none
  let mut diagnostics := #[]
  let mut commands := #[]
  repeat
    let before := state
    let start ← IO.monoMsNow
    let (stx, state', parser') ← step inputCtx state parser
    let ms := (← IO.monoMsNow) - start
    let scope := state'.scopes.head!
    if let some found := diagnostic? text stx ms then diagnostics := diagnostics.push found
    if let (some range, false) := (range? stx, Parser.isTerminalCommand stx) then
      let head := ((sub text range.start range.stop).takeWhile (· != '\n')).toString
      commands := commands.push { kind := commandKind stx, text := head, range, ms }
    state := { state' with messages := {}, infoState := { enabled := true } }
    parser := parser'
    if isTheorem stx && hasBy stx then
      if let some range := range? stx then
        let ok := (← failure? state'.messages).isNone
        if known.isNone then known := some (closers.filter (parses state'.env))
        let trees := state'.infoState.trees.toArray
        let (steps, goals) := steps text (known.getD #[]) trees
        let (simps, simpGoals) := simpCalls text trees
        let const := constantOf state'.env scope stx
        let decl : Decl :=
          { key := s!"{file}:{range.start}", name := (declName stx).getD "", kind := "theorem", range, line := lineNumber text range.start,
            ok, steps, simps, pieces := pieces text stx, probes := ← probesFor state'.env scope const true }
        loaded := loaded.push { decl, before := some before, goals, simpGoals, const, after := some state'.env }
    else if let some range := range? stx then
      let found := definitionPieces text (hasAtom "private" stx[0]) (binderNames stx) stx
      let const := constantOf state'.env scope stx
      let probes ← if commandKind stx == "definition" then probesFor state'.env scope const false else pure #[]
      unless found.isEmpty && probes.isEmpty do
        let decl : Decl :=
          { key := s!"{file}:{range.start}", name := (declName stx).getD "", kind := "definition", range,
            line := lineNumber text range.start, ok := (← failure? state'.messages).isNone, steps := #[], simps := #[],
            pieces := found, probes }
        loaded := loaded.push { decl, before := some before, goals := #[], const, after := some state'.env }
    if Parser.isTerminalCommand stx then break
  return { options, file, text, loaded, diagnostics, commands }

end Xlint
