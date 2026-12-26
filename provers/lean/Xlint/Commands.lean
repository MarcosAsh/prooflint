/-
What a top-level command is: a theorem, a definition, or a `#` command that proves nothing.
-/
import Xlint.Protocol

open Lean Elab

namespace Xlint

partial def hasBy (stx : Syntax) : Bool :=
  stx.getKind == ``Lean.Parser.Term.byTactic || stx.getArgs.any hasBy

partial def declName (stx : Syntax) : Option String :=
  if stx.getKind == ``Lean.Parser.Command.declId then some stx[0].getId.toString
  else stx.getArgs.findSome? declName

/-- Mathlib's `lemma` is a command of its own kind. -/
def isTheorem (stx : Syntax) : Bool :=
  (stx.getKind == ``Lean.Parser.Command.declaration && stx[1].getKind == ``Lean.Parser.Command.theorem) ||
    stx.getKind.toString.endsWith "lemma"

/-- Search commands are only of use while writing. -/
def exploration : List String := ["#find", "#loogle", "#leansearch", "#moogle", "#help"]

/-- These compute or check something, and may be meant as tests. -/
def tests : List String :=
  ["#eval", "#reduce", "#guard", "#guard_msgs", "#guard_expr", "#lint", "#test", "#assert_no_sorry", "#norm_num",
    "#simp", "#check_failure"]

partial def firstAtom (stx : Syntax) : Option String :=
  match stx with
  | .atom _ value => some value
  | .node _ _ args => args.findSome? firstAtom
  | _ => none

/-- A `#` command, with the whole lines it fills. -/
def diagnostic? (text : String) (stx : Syntax) (ms : Nat) : Option Diagnostic := do
  let name ← firstAtom stx
  guard (name.startsWith "#")
  let r ← range? stx
  let (first, _) := lineOf text r.start
  let (_, next) := lineOf text r.stop
  let whole := blank (sub text first r.start) && blank (sub text r.stop next)
  let category := if exploration.contains name then "exploration" else if tests.contains name then "test" else "noise"
  some { name, text := ((sub text r.start r.stop).takeWhile (· != '\n')).toString, category,
         range := if whole then { start := first, stop := next } else r, line := lineNumber text r.start, ms }

/-- `theorem`, `def` or `instance` for a declaration, also under `open ... in`, else the
command's own name, like `open`. -/
partial def commandKind (stx : Syntax) : String :=
  if stx.getKind == ``Lean.Parser.Command.in then commandKind stx[2] else
  let kind := if stx.getKind == ``Lean.Parser.Command.declaration then stx[1].getKind else stx.getKind
  match kind with
  | .str _ last => last
  | _ => kind.toString

end Xlint
