module
public import Solutions.Calendar.Widths

/-! Assembly of the numerical table for the finite state device.
The only input-size requirement is on the outgoing physical wires
before balancing. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Competing.Memory
open scoped Classical
namespace Competing.Calendar
variable {n : ℕ}

def chooseGate (i : Pos n) : Option (Fin n) :=
  if h : i ∈ Set.range gate then some h.choose else none

@[simp] theorem choose_gate (j : Fin n) : chooseGate (gate j) = some j := by
  have hm : gate j ∈ Set.range gate := ⟨j,rfl⟩
  rw [chooseGate,dite_eq_left hm,(gate_inj n) hm.choose_spec]

@[simp] theorem choose_flat (j : Fin n) : chooseGate (flat j) = none :=
  dite_eq_right fun ⟨i,hi⟩ => before_ne j i hi.symm

theorem choose_end {i : Pos n} (h : d0 (2*n) ≤ i) : chooseGate i = none :=
  dite_eq_right fun ⟨j,hj⟩ => (gate_lt j).not_ge (hj.symm ▸ h)

theorem gate_ref (j : Fin n) : ref (gate j) = true := decide_eq_true (gate_lt j).le

namespace Board
variable (B : Board n)

def line (i : Pos n) (k : Step n) :=
  if ref i then
    match chooseGate i with
    | none => 0
    | some j => B.W.slope j k
  else B.slope (decide (i = c1 (2*n))) k

def tune (i : Pos n) := (chooseGate i).elim false B.input

def table : Memory.Table (2*n) (memory n) :=
  ⟨B.δ,B.width,B.line,samples n,B.tune⟩

structure Valid : Prop where
  small : B.Small
  wire : B.W.Valid
  spread : ∀ i, B.input i = true → B.W.amount i < 99/800
  enough : 8 ≤ B.height (Fin.last n)
  space : ∀ i, B.start i + B.lam < B.height i.castSucc

@[simp] theorem gate_line (j) (k) : B.line (gate j) k = B.W.slope j k := by
  simp [line,gate_ref]
@[simp] theorem flat_line (j) (k) : B.line (flat j) k = 0 := by
  have h : ref (flat j) = true := decide_eq_true ((flat_lt j).trans (gate_lt j)).le
  simp [line,h]
@[simp] theorem end_line (k) : B.line (d0 (2*n)) k = 0 := by
  have h : ref (d0 (2*n)) = true := decide_eq_true le_rfl
  simp [line,h,choose_end le_rfl]
@[simp] theorem one_line (k) : B.line (c1 (2*n)) k = B.slope true k := by simp [line]
@[simp] theorem two_line (k) : B.line (c2 (2*n)) k = B.slope false k := by simp [line]

theorem tuning {i} (hi : B.tune i = true) : ∃ j, B.input j = true ∧ i = gate j := by
  rw [tune,chooseGate] at hi
  split at hi
  next h => exact ⟨h.choose,hi,h.choose_spec.symm⟩
  contradiction

theorem sum_zero (i : Pos n) (hi : ref i = true) : ∑ k, B.line i k = 0 := by
  simp only [line,hi,ite_true]
  cases chooseGate i with
  | none => simp
  | some j => exact B.W.zero j

variable {B}
namespace Valid
variable (h : B.Valid)
include h

theorem widths (i) : 0 < B.width i := by
  by_cases hi : i ≤ d0 (2*n)
  · rcases block hi with rfl|⟨j,rfl⟩|⟨j,rfl⟩
    · rw [B.width₀];linarith [h.enough]
    · rw [B.width_flat]; exact sub_pos.mpr (h.space j)
    rw [B.width_gate]; exact h.small.width
  rcases first_second hi with rfl|rfl
  · rw [B.width₁];norm_num
  rw [B.width₂];norm_num

theorem bound (i k) : |B.line i k| ≤ 1/4 := by
  rw [line]
  split
  · cases chooseGate i with
    | none => norm_num
    | some j => exact h.wire.small j k
  exact h.small.bound _ _

theorem input_size (i) (hi : B.tune i = true) :
    ∑ k, 2*|B.line i k| / (99/100) < 1/2 := by
  obtain ⟨j,hj,rfl⟩ := B.tuning hi
  simp only [gate_line,← sum_div,← mul_sum]
  linarith [B.W.budget j,h.spread j hj]

theorem fits : B.table.Fits := by
  refine ⟨h.small.pos,h.small.small,h.widths,B.total,B.width₁,B.width₂,
    h.enough.trans_eq B.width₀.symm,B.end_line,sample_count n,h.bound,B.sum_zero,?_,?_,?_,h.input_size⟩
  · intro i hi
    simp only [table,line,hi,Bool.false_eq_true,↓reduceIte]
    exact h.small.increase _
  · intro i hi k hk
    simp only [table,line,hi,Bool.false_eq_true,↓reduceIte]
    exact B.sample _ hk
  intro i hi k hk
  simp only [table,line,hi,Bool.false_eq_true,↓reduceIte]
  exact h.small.other _ hk

end Valid
end Board
end Competing.Calendar
