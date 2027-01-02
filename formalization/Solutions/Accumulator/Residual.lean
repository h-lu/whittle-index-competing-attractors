module
public import Solutions.Accumulator.Baseline

/-! Bounds on the summation and rectification rows before the first comparison. The copy tolerances are uniform over the prefix. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Function
open scoped Classical
namespace Competing

open Memory Function
namespace Calendar
open Logic Logic.Gate
namespace Relay
variable {I : Type} [Fintype I] {U : Logic.Table I} {n s t k l r u a b j T : ℕ}
  {w δ : ℚ} {β η : ℝ} {y : ℕ → ℝ} {i : Fin U.circuit.n}
  {g : Gate I}

local notation "C" => U.circuit
local notation "nn" => U.circuit.n
local notation "B" => U.circuit.layout.board w δ
local notation "L" => period nn
local notation "H" => half nn
local notation "S" => span nn
local notation "D" => (δ:ℝ)
local notation "v" => Signal.activity y
local notation "G" => Board.gates B y
local notation "O" => rows G

local notation "F" => Fin U.circuit.n → ℝ
local notation "Z" => fun t i => Board.raw B i (y (t+slot i.succ))
variable {p q z : Fin U.circuit.n → ℝ}

local notation "A" => fun j : ℕ => rows G (j*L)
local notation "Zₗ" => fun j : ℕ => pre U w δ y (j*L)
local notation "ℳ" => fun j : ℕ => Signal.activity y (j*L)
local notation "Δ" => fun j : ℕ => disturbance U w δ β y (j*L)

local notation "M" => Circuit.avg C
local notation "X" => fun j : ℕ => rows G (j*L-H)
local notation "P" => fun j : ℕ => Circuit.avg C ((A) j) power

variable {m : ℕ} {d c : Bool} {e x : ℝ}
local notation "atG" => fun (j : ℕ) (d : Gate I) => Circuit.avg C ((A) j) d

local notation "readings" => Calendar.read ∘ z
local notation "R" => (U.R:ℝ)
local notation "J" => (U.S:ℝ)

variable {g' : Bool → Gate I}
local notation "uₖ" => fun k d => Signal.u U d ((A) k)
local notation "tₖ" => fun k d => tval U ((A) k) d

local notation "D₀" => ((U.P.sensitivity:ℝ)+1)
local notation "initD" => Circuit.avg C ((A) (a+1)) (ready 0)
local notation "initT" => Circuit.avg C ((A) (a+1)) tape

variable {rest : I → ℚ}

theorem Around.below {r : ℝ} (h : Around U p g x η) (hx : x+η ≤ r) : Below U p g r :=
  fun i hi => by linarith only [(abs_le.mp (h i hi)).2,hx]
theorem Below.zero (h : Below U p g x) (hp : U.Legal p) : Around U p g 0 x :=
  fun i hi => by rw [sub_zero,abs_of_nonneg (hp i).1];exact h i hi

theorem Around.cut {r : ℝ} (h : Around U z g x η) (hx : x+η ≤ r) (hr : 0 ≤ r) :
    Below U readings g r := fun i hi => high_read hr (h.below hx i hi)

namespace Approach
variable (h : Approach U w δ β y T a b η m rest s e)
include h

theorem signed (hk : s ≤ k) (hu : k < m) (d c : Bool) :
    Below U ((A) (k+1)) (first d c) (4*e) ∧
    Below U ((A) (k+1)) (toggle d c) (4*e) ∧
    Below U ((A) (k+1)) (finalPair d c) (4*e) := by
  have hs := h.start;have ha := h.early
  obtain ⟨h₁,h₂,h₃⟩ := h.twins (by omega : 6000 ≤ k) hu.le d
  have ht := h.run (by omega : 6000 ≤ k) hu
  have hw := (h.weight_mean hk hu.le).mean
  have hl := (Logic.Table.mean_unit (legal (U := U) (w := w) (δ := δ) (y := y) k) weight).1
  have hh := (h.working hk hu.le (U.P.out d)).mean
  rw [h.settled.silent,Rat.cast_zero,sub_zero] at hh
  obtain ⟨he,hj,hr,_⟩ := h.tiny hk hu.le
  have hv : 0 ≤ 4*e := by linarith [h.nonneg]
  refine ⟨(ht.twin_first d c h₁).cut ?_ hv,(ht.twin_toggle d c h₁).cut ?_ hv,
    (ht.twin_final d c h₃ h₂).cut ?_ hv⟩
  all_goals rw [h.central (by omega) hu.le];linarith [(abs_le.mp hh).2,h.nonneg]

theorem part_small (hk : s ≤ k) (hu : k < m) (d c : Bool) :
    Below U ((A) (k+1)) (part d c) (3*e) := by
  have hs := h.start;have ha := h.early
  have ht : |sgn c * tval U ((A) k) d| ≤ 2*(k:ℝ)^2*η := by
    rw [mul_assoc]
    exact sign_bound c (h.twins (by omega : 6000 ≤ k) hu.le d).2.2.mean
  obtain ⟨he,_,hr,_⟩ := h.tiny hk hu.le
  refine ((h.on (by omega : a < k) hu).parts d c).below ?_
  have hh := high_read (by linarith [h.nonneg] : 0 ≤ 2*e)
    ((abs_le.mp ht).2.trans (by linarith))
  linarith

theorem delays (hk : s ≤ k) (hu : k < m) :
    Below U ((A) (k+1)) (time false) (2*e) ∧
    Below U ((A) (k+1)) (weightCopy false) (4*e) := by
  have hs := h.start;have ha := h.early
  have ht := (h.on (by omega : a < k) hu).delay false
  have he := (h.tiny hk hu.le).1
  simp only [Bool.false_eq_true,ite_false] at ht
  exact ⟨ht.1.below (by linarith [(h.clock_mean hk hu.le).mean]),
    ht.2.below (by linarith [(h.weight_mean hk hu.le).mean])⟩

theorem delays₂ (hk : s+1 ≤ k) (hu : k < m) :
    Below U ((A) (k+1)) (time true) (3*e) ∧
    Below U ((A) (k+1)) (weightCopy true) (5*e) := by
  have hs := h.start
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ k)
  have ht := (h.on (by omega : a < k+1) hu).delay true
  have hh := h.delays (by omega : s ≤ k) (by omega)
  have he := (h.tiny (by omega : s ≤ k) (by omega)).1
  simp only [ite_true] at ht
  exact ⟨ht.1.below (by linarith [hh.1.mean]),ht.2.below (by linarith [hh.2.mean])⟩

theorem mag_small (hk : s+1 ≤ k) (hu : k < m) (d : Bool) :
    Below U ((A) (k+1)) (mag d) (7*e) := by
  have hs := h.start
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ k)
  have ht := (h.on (by omega : a < k+1) hu).magnitude d
  have hh (c) := (h.part_small (by omega : s ≤ k) (by omega) d c).mean
  have he := (h.tiny (by omega : s ≤ k) (by omega)).1
  have hl := high_read (by linarith [h.nonneg] : 0 ≤ 6*e)
    (show (M) ((A) (k+1)) (part d true)+(M) ((A) (k+1)) (part d false) ≤ 6*e by
      linarith [hh true,hh false])
  exact ht.below (by linarith)

theorem final_rows (hk : s+2 ≤ k) (hu : k < m) (d : Bool) :
    Below U ((A) (k+1)) (carry d) (8*e) ∧
    Below U ((A) (k+1)) (offsetGate d) (8*e) := by
  have hs := h.start
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ k)
  have ht := h.on (by omega : a < k+1) hu
  have hm (c) := (h.mag_small (by omega : s+1 ≤ k) (by omega) c).mean
  have he := (h.tiny (by omega : s ≤ k) (by omega)).1
  have hv := (h.delays₂ (by omega : s+1 ≤ k) (by omega)).2.mean
  have hp := Logic.Table.mean_unit ht.legal
  have hh : sgn d*delta ((M) ((A) (k+1))) mag ≤ 7*e := by
    cases d <;> norm_num [sgn,sign,delta] <;>
      linarith [hm true,hm false,(hp (mag false)).1,(hp (mag true)).1]
  constructor
  · exact (ht.transfer d).below (by linarith [hm d])
  apply (ht.offset d).below
  apply le_trans (add_le_add_left (high_read (by linarith [h.nonneg] : 0 ≤ 7*e) ?_) _)
  · linarith
  linarith [(hp (time true)).1,h.nonneg]

end Approach

end Relay
end Calendar
end Competing
