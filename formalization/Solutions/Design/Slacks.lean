module
public import Solutions.Design.Schedule

/-! Exact zero-charge slacks and the least activation slack below
the neutral controller, for any common positive scaling. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
namespace Competing.Memory
open Node
variable {m p : ℕ} {A : Hardware m p} {S : Scale}

theorem ctrl_le (i : Ctrl m) : i ≤ c2 m := by rw [c2,Fin.le_def];simp;omega

theorem memory_below {x : State (size m p)} (hx : low m p ≤ x) (i : Ctrl m) :
    x ≠ num (ctrl i) := by
  have ht : place m p i ≤ C₂ m p := (place_strict m p).monotone (ctrl_le i)
  have hh : C₂ m p < low m p := by rw [Fin.lt_def,(neighbors m p).2.2];omega
  exact ((ht.trans_lt hh).trans_le hx).ne'

theorem Hardware.low_mult (A : Hardware m p) {x : State (size m p)} (hx : low m p ≤ x) :
    A.mult (num.symm x) = 1 := by
  obtain ⟨y,rfl⟩ := num.surjective x
  rw [Equiv.symm_apply_apply]
  cases y with
  | ctrl i => exact (memory_below hx i rfl).elim
  | _ => simp [mult,response]

namespace Scale

def signed (S : Scale) (A : Hardware m p) (x : State (size m p)) :=
  A.mult (num.symm x) * S.raw m p x

def loss (S : Scale) (A : Hardware m p) (x : State (size m p)) (u : Bool) :=
  if u then max (-(S.signed A x)) 0 else max (S.signed A x) 0

def unit (S : Scale) := S.one*S.first

structure Tied (S : Scale) (A : Hardware m p) : Prop where
  numbers : S.Valid
  legal : A.Legal
  slopes : A.slopes
  one : A.mult (ctrl (c1 m)) = S.one
  two : A.mult (ctrl (c2 m)) = S.two
  upper : ∀ x, x ≤ D₀ m p → A.mult (num.symm x) = 1

namespace Tied
variable (h : S.Tied A)
include h

theorem unit_pos : 0 < S.unit := mul_pos h.numbers.one h.numbers.pos

theorem multiplier (i : State (size m p)) (u : Bool) :
    (A.arm (S.prices m p)).real.slack 0 i u = ((S.mul * S.loss A i u:ℚ):ℝ) := by
  have hh := h.numbers.strict m p
  have hv := h.legal.valid h.slopes hh
  have hs := hv.slack (h.legal.sides hh (S.base_zero ..)) i
  rw [h.legal.factor hh (S.base_zero ..)] at hs
  have hz := h.numbers.mul.le
  cases u
  · rw [hs.1]
    simp only [Pricing.Design.v,Hardware.design,prices,loss,Bool.false_eq_true,↓reduceIte,
      signed,mul_max_of_nonneg _ _ hz,mul_zero]
    push_cast
    congr 1;ring
  rw [hs.2]
  simp only [Pricing.Design.v,Hardware.design,prices,loss,↓reduceIte,signed,
    mul_max_of_nonneg _ _ hz,mul_zero]
  push_cast
  congr 1;ring

theorem least : S.loss A (C₁ m p) true = S.unit := by
  have he : A.mult (num.symm (C₁ m p)) = S.one := by
    rw [C₁,Equiv.symm_apply_apply,h.one]
  rw [loss,ite_eq_left rfl,signed,he,c₁,mul_neg,neg_neg,max_eq_left (show 0 ≤ S.one*S.first from h.unit_pos.le)]
  rfl

theorem second : S.loss A (C₂ m p) true = S.two*S.cost/2 := by
  have he : A.mult (num.symm (C₂ m p)) = S.two := by
    rw [C₂,Equiv.symm_apply_apply,h.two]
  rw [loss,ite_eq_left rfl,signed,he,c₂,show -(S.two*(-S.cost/2)) = S.two*S.cost/2 by ring,
    max_eq_left (by have := h.numbers.two; have := h.numbers.low;positivity)]

theorem first_low : S.loss A (low m p) true = S.cost := by
  rw [loss,ite_eq_left rfl,signed,A.low_mult le_rfl,low_price,one_mul,neg_neg,
    max_eq_left h.numbers.low.le]

theorem cheapest {i} (hi : D₀ m p < i) : S.unit ≤ S.loss A i true := by
  obtain ⟨h1,h2,h3⟩ := neighbors m p
  by_cases he : i = C₁ m p
  · rw [he,h.least]
  by_cases hf : i = C₂ m p
  · rw [hf,h.second];exact h.numbers.first_bound.2.2.le
  have hi' : low m p ≤ i := by
    simp only [Fin.ext_iff,Fin.lt_def,Fin.le_def] at *
    omega
  rw [loss,ite_eq_left rfl,signed,A.low_mult hi',one_mul]
  exact le_max_of_le_left (h.numbers.first_bound.2.1.le.trans (by linarith [S.below_le hi']))

theorem positive : 0 < (A.arm (S.prices m p)).real.slack 0 (C₁ m p) true := by
  rw [h.multiplier,h.least]
  exact Rat.cast_pos.mpr (mul_pos h.numbers.mul h.unit_pos)

theorem compare {i} (hi : D₀ m p < i) :
    (A.arm (S.prices m p)).real.slack 0 (C₁ m p) true ≤
      (A.arm (S.prices m p)).real.slack 0 i true := by
  rw [h.multiplier,h.multiplier,h.least]
  exact Rat.cast_le.mpr (mul_le_mul_of_nonneg_left (h.cheapest hi) h.numbers.mul.le)

theorem high {i} (hi : i < D₀ m p) : S.loss A i false = abovePrice m p i := by
  rw [loss,ite_eq_right (by decide),signed,h.upper i hi.le,one_mul,S.high hi,
    max_eq_left (zero_le_one.trans (above_price hi).1)]

end Tied
end Scale
end Competing.Memory
