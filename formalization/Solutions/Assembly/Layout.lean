module
public import Solutions.Assembly.Layers

/-! Physical wire inventory. Every expression in a row has all its
children present. The period is fixed before any input is loaded. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Function
open scoped Classical
namespace Competing.Calendar.Assembly
open Machine
variable {I : Type} {v u p a b : ℝ}
namespace Spec
variable [Fintype I] (S : Spec I)

def depth := (Finset.univ : Finset (Slot I)).sup (fun i => (S.root i).depth) + 7
def cycles := S.depth + 1
def library := (Finset.univ : Finset (Slot I)).biUnion (fun i => (S.root i).tree)

theorem depth_size : 7 ≤ S.depth := Nat.le_add_left ..
theorem cycles_size : 8 ≤ S.cycles := Nat.succ_le_succ S.depth_size
theorem cycles_pos : 0 < S.cycles := lt_of_lt_of_le (by decide) S.cycles_size

theorem deep (i) : (S.root i).depth ≤ S.depth := by
  unfold depth
  exact le_trans (Finset.le_sup (f := fun i => (S.root i).depth) (mem_univ i)) (Nat.le_add_right ..)

theorem has (i) : S.root i ∈ S.library :=
  mem_biUnion.mpr ⟨i,mem_univ _,Form.self _⟩

theorem sub {e : Form I} (h : e ∈ S.library) : e.tree ⊆ S.library := by
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp h
  exact fun _ he => mem_biUnion.mpr ⟨i,mem_univ _,Form.down hi he⟩

inductive Sync
  | ready | rise | once | twice | spread | middle | pulse | mask | pick
  deriving DecidableEq

instance : Fintype Sync where
  elems := {.ready,.rise,.once,.twice,.spread,.middle,.pulse,.mask,.pick}
  complete i := by cases i <;> simp

inductive Wire (S : Spec I)
  | sync (b : Sync)
  | bank (i : Slot I)
  | layer (k : Fin S.depth) (e : {e // e ∈ S.library})
  | replica (i : Bool)
  | excess (i : Bool)
  | shift (i : Bool) (j : Fin S.cycles)
  | emit (i : Bool)
  deriving Fintype

open Wire Line

def syncRow : Sync → Line (Wire S)
  | .ready => start
  | .rise => start - pin (sync .ready)
  | .once => pin (sync .rise)
  | .twice => pin (sync .once)
  | .spread => pin (sync .rise) + pin (sync .once) + pin (sync .twice)
  | .middle => pin (sync .once)
  | .pulse => pin (sync .spread)
  | .mask => pin (sync .spread) - input
  | .pick => pin (sync .middle)

def sourceRow : Slot I → Line (Wire S)
  | .scale => pin (sync .pulse)
  | .weight => pin (sync .pick)
  | .data i =>
    match S.source i with
    | .blank => 0
    | .tape => pin (sync .pulse) - pin (sync .mask)
    | .cold => pin (sync .pulse)

def link : ℕ → Form I → Line (Wire S)
  | 0, .input i => pin (bank i)
  | 0, .op .. => 0
  | k+1, e =>
    if h : k < S.depth ∧ e ∈ S.library then pin (layer ⟨k,h.1⟩ ⟨e,h.2⟩) else 0

def evaluate (k : ℕ) : Form I → Line (Wire S)
  | .input i => S.link k (.input i)
  | .op a x b y c z => a • S.link k x + b • S.link k y + c • S.link k z

def row : Wire S → Line (Wire S)
  | sync b => S.syncRow b
  | bank i => (1/2:ℚ) • S.link S.depth (S.root i) + S.sourceRow i
  | layer k e => S.evaluate k.val e.val
  | replica i => pin (bank (.data (S.out i)))
  | excess i => pin (bank (.data (S.out i))) - (2:ℚ) • pin (bank .weight)
  | Wire.shift i j =>
    if h : j.val = 0 then pin (replica i) - pin (excess i) else
      pin (Wire.shift i ⟨j.val-1,by omega⟩)
  | emit i => collect (Wire.shift i)

def program : Logic.Program (Wire S) := Line.make emit S.row

abbrev Trace := ℕ → Wire S → ℝ
def Law (z : S.Trace) (p d t : ℕ → ℝ) :=
  ∀ k i, z (k+1) i = gate (p k) (Line.eval (z k) (d k) (t k) (S.row i))

def valid (z : S.Trace) := ∀ k i, U (z k i)
def sourceAt (z : S.Trace) (k : ℕ) : Slot I → ℝ := z k ∘ bank

theorem law_iff (z : S.Trace) (p d t : ℕ → ℝ) :
    S.Law z p d t ↔ ∀ k i, z (k+1) i =
      read (S.program.step (p k) (d k) (t k) 0 (z k) i) := by
  simp only [Law,program,Line.update,gate]

end Spec
end Competing.Calendar.Assembly
