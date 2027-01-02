module
public import Mathlib.Data.Nat.Digits.Defs
public import Mathlib.Data.Rat.Defs
public import Mathlib.Algebra.Order.Field.Rat

/-! One explicit choice of the tape conventions left open by §4.1 and Appendix B.2.
This module executes on small descriptions. It has no oracle or output parameter. -/
@[expose] public section
set_option autoImplicit false
namespace Competing.Tape

abbrev Bits := List Bool
def bits (n : ℕ) : Bits :=
  if n = 0 then [false] else ((Nat.digits 2 n).reverse.map (· == 1))

def numeral (w : Bits) : ℕ := w.foldl (fun n b => 2*n + b.toNat) 0
def frame (n : ℕ) : Bits := List.replicate (bits n).length true ++ false :: bits n

/-- Nonempty binary numeral, most significant bit first, with a unary length. -/
def readNat (w : Bits) : Option (ℕ × Bits) := do
  let k := (w.takeWhile id).length
  guard (0 < k && 2*k+1 ≤ w.length)
  let body := (w.drop (k+1)).take k
  let n := numeral body
  guard (bits n == body)
  return (n, w.drop (2*k+1))

/-- State and scanned symbol form the key. The alphabet is blank, 0, 1, end.
Direction and output codes 0,1,2 mean left/stay/right and none/0/1. -/
structure Instruction where
  state : ℕ
  scanned : ℕ
  write : ℕ
  direction : ℕ
  next : ℕ
  emit : ℕ
  deriving Repr, DecidableEq

abbrev Table := List Instruction

def readRow (w : Bits) : Option (Instruction × Bits) := do
  let (s, w) ← readNat w
  let (a, w) ← readNat w
  let (b, w) ← readNat w
  let (m, w) ← readNat w
  let (t, w) ← readNat w
  let (o, w) ← readNat w
  guard (a < 4 && b < 4 && m < 3 && o < 3)
  return (⟨s,a,b,m,t,o⟩, w)

def rows : ℕ → Bits → Option Table
  | 0, w => if w.isEmpty then some [] else none
  | k+1, w => do
      let (a, rest) ← readRow w
      let more ← rows k rest
      guard (!more.any fun b => a.state == b.state && a.scanned == b.scanned)
      return a :: more

/-- The positive index is the description with a leading 1. Invalid tables idle.
The length check prevents recursion on a huge declared length in a short table. -/
def decode (e : ℕ) : Table :=
  if e = 0 then [] else
    match readNat (bits e).tail with
    | none => []
    | some (n, w) => if n ≤ w.length then (rows n w).getD [] else []

structure Config where
  state : ℕ
  left : List ℕ
  right : List ℕ
  output : Bits
  deriving Repr

def start (e : ℕ) : Config :=
  ⟨0, [], ((bits e).map fun b => 1 + b.toNat) ++ [3], []⟩

/-- Left stack nearest first. Right stack starts with the head. Both have blank
tails. A missing instruction halts without emitting additional bits. -/
def step (T : Table) (x : Config) : Config :=
  match T.find? (fun r => r.state == x.state && r.scanned == x.right.headD 0) with
  | none => x
  | some r =>
    let (l, w) := match r.direction with
      | 0 => (x.left.tail, x.left.headD 0 :: r.write :: x.right.tail)
      | 1 => (x.left, r.write :: x.right.tail)
      | _ => (r.write :: x.left, x.right.tail)
    let out := if r.emit = 0 then x.output else x.output ++ [r.emit == 2]
    ⟨r.next, l, w, out⟩

def run (T : Table) (x : Config) : ℕ → Config
  | 0 => x
  | n+1 => step T (run T x n)

def readTarget (w : Bits) : Option (ℚ × Bits) := do
  let (a, w) ← readNat w
  let (b, w) ← readNat w
  guard (0 < b && a ≤ b)
  return ((a : ℚ) / b, w)

/-- Only complete targets before the first malformed or incomplete word. -/
def parse : ℕ → Bits → List ℚ
  | 0, _ => []
  | n+1, w =>
    match readTarget w with
    | none => []
    | some (v, rest) => v :: parse n rest

def complete (e s : ℕ) : List ℚ :=
  let w := (run (decode e) (start e) s).output
  parse w.length w

/-- Construction 4.1. The second component counts targets already removed.
Indexing the completed prefix retains old, still unserved targets. -/
def serve (s : ℕ) (targets : List ℚ) (x : ℚ × ℕ) : ℚ × ℕ :=
  match targets[x.2]? with
  | none => x
  | some v =>
    let h := max (x.1 - 1/(s : ℚ)) (min v (x.1 + 1/(s : ℚ)))
    (h, if h = v then x.2 + 1 else x.2)

def queue (e : ℕ) : ℕ → ℚ × ℕ
  | 0 => (0,0)
  | s+1 => serve (s+1) (complete e (s+1)) (queue e s)

def h (e s : ℕ) : ℚ := if e = 0 then 0 else (queue e s).1

end Competing.Tape
