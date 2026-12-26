/-
The tactics that close a goal, the simp calls, and what to try in their place.
-/
import Xlint.Protocol

open Lean Elab

namespace Xlint

/-- Tactics tried in place of a step. Those the file's imports do not know are dropped on load. -/
def closers : Array String :=
  #["simp", "simp_all", "omega", "grind", "decide", "rfl", "trivial", "assumption", "contradiction",
    "aesop", "linarith", "nlinarith", "positivity", "norm_num", "ring", "tauto", "abel", "gcongr", "fun_prop"]

/-- Tactics that take the step's own `[...]` list. -/
def listTactics : Array String := #["simp", "simp only", "simp_all", "norm_num"]

def parses (env : Environment) (tactic : String) : Bool :=
  (Parser.runParserCategory env `tactic tactic).isOk

/-- The step's `[...]` list, if its text has one at the top level. -/
def listOf (text : String) : Option String := do
  let parts := text.splitOn "["
  guard (parts.length == 2)
  let inner := (parts[1]!.splitOn "]")
  guard (inner.length == 2 && blank inner[1]!)
  some ("[" ++ inner[0]! ++ "]")

def candidates (known : Array String) (text : String) : Array String :=
  let own := match listOf text with
    | some list => listTactics.map (· ++ " " ++ list)
    | none => #[]
  (own ++ known).filter (· != text)

partial def tacticInfos (ctx? : Option ContextInfo) : InfoTree → Array (ContextInfo × TacticInfo)
  | .context c t => tacticInfos (c.mergeIntoOuter? ctx?) t
  | .node info children =>
    let here := match ctx?, info with
      | some ctx, .ofTacticInfo ti => #[(ctx, ti)]
      | _, _ => #[]
    children.foldl (fun found child => found ++ tacticInfos ctx? child) here
  | .hole _ => #[]

def blockKinds : List Name :=
  [``Lean.Parser.Tactic.tacticSeq, ``Lean.Parser.Tactic.tacticSeq1Indented,
    ``Lean.Parser.Tactic.tacticSeqBracketed, ``Lean.Parser.Term.byTactic]

partial def hasNested (stx : Syntax) : Bool :=
  blockKinds.contains stx.getKind || stx.getArgs.any hasNested

/-- A step is a tactic of the source, with no tactic block inside, that closes the first goal and
leaves the others. -/
def isStep (ti : TacticInfo) : Bool :=
  (ti.stx.getHeadInfo matches .original ..) && !ti.stx.isAtom && ti.stx.getKind != nullKind &&
    !hasNested ti.stx &&
    match ti.goalsBefore with
    | goal :: rest => ti.goalsAfter == rest && !ti.goalsAfter.contains goal
    | [] => false

def steps (text : String) (known : Array String) (trees : Array InfoTree) :
    Array Step × Array (ContextInfo × TacticInfo) := Id.run do
  let mut found : Array (Range × ContextInfo × TacticInfo) := #[]
  for tree in trees do
    for (ctx, ti) in tacticInfos none tree do
      let some range := range? ti.stx | continue
      if isStep ti && !found.any (·.1 == range) then found := found.push (range, ctx, ti)
  let sorted := found.qsort (·.1.start < ·.1.start)
  let step (range : Range) : Step :=
    let source := sub text range.start range.stop
    { text := source, range, line := lineNumber text range.start, candidates := candidates known source }
  return (sorted.map (step ·.1), sorted.map fun (_, ctx, ti) => (ctx, ti))

/-- The `simp?` form of a simp call that has no `only`, which makes Lean propose one that has. -/
def asking (text : String) : Option String := do
  let name ← ["simp_all", "simpa", "simp"].find? (text.startsWith ·)
  let rest := (text.drop name.length).toString
  guard (rest.isEmpty || rest.startsWith " " || rest.startsWith "[" || rest.startsWith "\n")
  guard ((rest.splitOn " only").length == 1)
  some (name ++ "?" ++ rest)

/-- The simp calls of the source that `simp?` can narrow. One that ran on several goals is left
out, since each goal may need other rules. -/
def simpCalls (text : String) (trees : Array InfoTree) : Array Step × Array (ContextInfo × TacticInfo) := Id.run do
  let mut found : Array (Range × ContextInfo × TacticInfo) := #[]
  let mut again : Array Range := #[]
  for tree in trees do
    for (ctx, ti) in tacticInfos none tree do
      let some range := range? ti.stx | continue
      unless (ti.stx.getHeadInfo matches .original ..) && !hasNested ti.stx do continue
      unless (asking (sub text range.start range.stop)).isSome do continue
      if found.any (·.1 == range) then again := again.push range else found := found.push (range, ctx, ti)
  let sorted := (found.filter (!again.contains ·.1)).qsort (·.1.start < ·.1.start)
  let call (range : Range) : Step :=
    { text := sub text range.start range.stop, range, line := lineNumber text range.start, candidates := #[] }
  return (sorted.map (call ·.1), sorted.map fun (_, ctx, ti) => (ctx, ti))

end Xlint
