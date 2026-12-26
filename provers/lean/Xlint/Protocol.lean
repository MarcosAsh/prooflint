/-
What the server sends and keeps, and the text helpers the other modules share. Offsets are bytes
into the file.
-/
import Lean

open Lean Elab

namespace Xlint

structure Range where
  start : Nat
  stop : Nat
  deriving ToJson, FromJson, BEq, Inhabited

structure Edit where
  range : Range
  text : String
  deriving ToJson, FromJson

structure Piece where
  kind : String
  text : String
  range : Range
  line : Nat
  /-- Texts the definition lints try in place of the piece. -/
  replacements : Array String := #[]
  /-- The list the piece is an item of, with its brackets. -/
  whole : Option Range := none
  deriving ToJson

structure Step where
  text : String
  range : Range
  line : Nat
  candidates : Array String
  deriving ToJson, Inhabited

structure Decl where
  key : String
  name : String
  kind : String
  range : Range
  line : Nat
  ok : Bool
  steps : Array Step
  simps : Array Step
  pieces : Array Piece
  /-- What a probe may test: `vacuous`, or `always` and `never`. -/
  probes : Array String := #[]
  deriving ToJson

/-- A command like `#eval`, which proves nothing. Its range is the lines to delete. -/
structure Diagnostic where
  name : String
  text : String
  category : String
  range : Range
  line : Nat
  ms : Nat
  deriving ToJson

/-- A top-level command, with the ms it took when the file was loaded. -/
structure Timed where
  kind : String
  text : String
  range : Range
  ms : Nat
  deriving ToJson

/-- How often `simp` tried a rule in one theorem, and how often it rewrote with it. -/
structure Rule where
  name : String
  tried : Nat
  used : Nat
  deriving ToJson

/-- A theorem as loaded: the state to check it from, and the goal each step closed. -/
structure Loaded where
  decl : Decl
  before : Option Command.State
  goals : Array (ContextInfo × TacticInfo)
  /-- The goals before each of `decl.simps`. -/
  simpGoals : Array (ContextInfo × TacticInfo) := #[]
  /-- The constant the command added, and the environment with it. -/
  const : Name := .anonymous
  after : Option Environment := none

structure State where
  /-- The `-D` options the server was started with. -/
  options : Options := {}
  file : String := ""
  text : String := ""
  loaded : Array Loaded := #[]
  diagnostics : Array Diagnostic := #[]
  commands : Array Timed := #[]

def sub (text : String) (start stop : Nat) : String :=
  String.Pos.Raw.extract text ⟨start⟩ ⟨stop⟩

/-- The byte offsets of the line that holds `pos`: its start and the start of the next line. -/
def lineOf (text : String) (pos : Nat) : Nat × Nat := Id.run do
  let bytes := text.toUTF8
  let mut start := pos
  while start > 0 && bytes[start - 1]! != 10 do start := start - 1
  let mut stop := pos
  while stop < bytes.size && bytes[stop]! != 10 do stop := stop + 1
  return (start, if stop < bytes.size then stop + 1 else stop)

def blank (s : String) : Bool := s.all Char.isWhitespace

def lineNumber (text : String) (pos : Nat) : Nat :=
  (sub text 0 pos).foldl (fun n c => if c == '\n' then n + 1 else n) 1

def range? (stx : Syntax) : Option Range :=
  stx.getRange?.map fun r => { start := r.start.byteIdx, stop := r.stop.byteIdx }

end Xlint
