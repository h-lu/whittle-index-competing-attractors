module
public import Solutions.OrbitCost.Interval

/-! Exact residual reduction to the one-dimensional reading.
This is the slack relative to the relaxation at charge zero. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset
namespace Competing.Memory.Scale
open Support
variable {m p : ℕ} {x : V (size m p)} {q : ℝ} {A : Hardware m p} {S : Scale}

def entry (S : Scale) (A : Hardware m p) (q : ℝ) (x : V (size m p)) (i) :=
  ∑ a, z q x i a * (S.loss A i a:ℝ)

def bill (S : Scale) (A : Hardware m p) (y : ℝ) :=
  (∑ i, parts A.w y i * (S.loss A (place m p i) (!ref i):ℝ)) +
    max (-y-1) 0 * S.cost

namespace Tied
variable (h : S.Tied A)
include h

theorem active_free {i} (hi : i ≤ D₀ m p) : S.loss A i true = 0 := by
  have hx := (h.numbers.anti m p).antitone hi
  rw [S.zero] at hx
  rw [loss,ite_eq_left rfl,signed,max_eq_right (neg_nonpos.mpr
    (mul_nonneg (A.mult_pos h.slopes _).le hx))]

theorem passive_free {i} (hi : D₀ m p ≤ i) : S.loss A i false = 0 := by
  have hx := (h.numbers.anti m p).antitone hi
  rw [S.zero] at hx
  rw [loss,ite_eq_right (by decide),signed,max_eq_right
    (mul_nonpos_of_nonneg_of_nonpos (A.mult_pos h.slopes _).le hx)]

theorem active_entry {i} (hi : i ≤ D₀ m p) :
    S.entry A q x i = (x i - Arm.allocation q x i)*(S.loss A i false:ℝ) := by
  simp only [entry,Fintype.sum_bool,priority_true,priority_false,h.active_free hi,
    Rat.cast_zero,mul_zero,zero_add]

theorem passive_entry {i} (hi : D₀ m p ≤ i) :
    S.entry A q x i = Arm.allocation q x i * (S.loss A i true:ℝ) := by
  simp only [entry,Fintype.sum_bool,priority_true,priority_false,h.passive_free hi,
    Rat.cast_zero,mul_zero,add_zero]

theorem ctrl_entry (hx : Competing.simplex x) (hp : A.Preset x) (i : Ctrl m) :
    S.entry A q x (place m p i) = (A.ε:ℝ) *
      (parts A.w (A.y q x) i * (S.loss A (place m p i) (!ref i):ℝ)) := by
  rw [← mul_assoc,← h.legal.amount_eq q hx hp]
  by_cases hi : ref i = true
  · rw [h.active_entry (i := place m p i) ((Hardware.ctrl_ref _).mp hi)]
    simp [usage,opposite,hi]
  have hl : ¬ place m p i ≤ D₀ m p := fun he => hi ((Hardware.ctrl_ref _).mpr he)
  rw [h.passive_entry (le_of_not_ge hl)]
  simp [usage,opposite,hi]

theorem total (hx : Competing.simplex x) (hp : A.Preset x)
    (hy : A.y q x ∈ Set.Icc (-3:ℝ) 12)
    (hl : 2*(A.ε:ℝ) ≤ x (low m p)) :
    ∑ i, S.entry A q x i = A.ε * S.bill A (A.y q x) := by
  have hh : D₀ m p < low m p := by
    obtain ⟨h1,h2,h3⟩ := neighbors m p
    rw [Fin.lt_def];omega
  rw [price_sum]
  · rw [h.passive_entry hh.le,h.first_low,h.legal.first_low hx hp hy.1 hl,bill,mul_add,mul_sum,
      mul_assoc]
    exact congrArg (· + _) (sum_congr rfl fun i _ => h.ctrl_entry hx hp i)
  · intro i hi
    have hu : place m p 0 ≤ D₀ m p := (place_strict m p).monotone (Fin.zero_le _)
    rw [h.active_entry (hi.le.trans hu),h.legal.filled hx hp hy.2 hi,sub_self,zero_mul]
  intro i hi
  rw [h.passive_entry (hh.le.trans hi.le),h.legal.empty hx hp hy.1 hl hi,zero_mul]

theorem scalar (hx : Competing.simplex x) (hp : A.Preset x)
    (hy : A.y q x ∈ Set.Icc (-3:ℝ) 12)
    (hl : 2*(A.ε:ℝ) ≤ x (low m p)) :
    (A.arm (S.prices m p)).real.residualAt q 0 x = (S.mul:ℝ)*A.ε * S.bill A (A.y q x) := by
  rw [mul_assoc,← h.total hx hp hy hl]
  simp only [Arm.residualAt,entry,h.multiplier,Rat.cast_mul,mul_sum,mul_left_comm]

end Tied
end Competing.Memory.Scale
