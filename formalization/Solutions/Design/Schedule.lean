module
public import Solutions.Design.Order

/-! A rational strictly ordered price list. The size of the first
low price will be set from input and tape copies. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
namespace Competing.Memory
open Node
local macro "position_order" : tactic =>
  `(tactic| (simp only [Fin.lt_def,Fin.le_def,Fin.ext_iff] at *;omega))
variable {m p : ℕ} {x y : State (size m p)}

def abovePrice (m p : ℕ) (i : State (size m p)) :=
  2 - (i.val:ℚ) / ((D₀ m p).val+1:ℚ)

theorem above_price {i : State (size m p)} (hi : i < D₀ m p) :
    abovePrice m p i ∈ Set.Icc (1:ℚ) 2 := by
  have h1 : (i.val:ℚ) < (D₀ m p).val := by exact_mod_cast hi
  unfold abovePrice
  constructor
  · have ht := (div_le_one (by positivity : 0 < ((D₀ m p).val+1:ℚ))).mpr (show
      (i.val:ℚ) ≤ (D₀ m p).val + 1 by linarith)
    linarith
  exact sub_le_self _ (by positivity)

theorem above_order (m p : ℕ) : StrictAnti (abovePrice m p) := by
  intro i j h
  apply sub_lt_sub_left
  exact div_lt_div_of_pos_right (by exact_mod_cast h) (by positivity)

structure Scale where
  cost : ℚ
  one : ℚ
  two : ℚ
  mul : ℚ

namespace Scale
variable (S : Scale)

def first := min S.cost (S.two*S.cost/2) / (4*(S.one+1))

def raw (m p : ℕ) (i : State (size m p)) :=
  if i < D₀ m p then abovePrice m p i else
  if i = D₀ m p then 0 else
  if i = C₁ m p then -S.first else
  if i = C₂ m p then -S.cost/2 else
  -S.cost - ((i.val:ℚ) - (low m p).val)

def prices (m p : ℕ) (i : State (size m p)) := S.mul * S.raw m p i

structure Valid : Prop where
  low : 0 < S.cost
  one : 0 < S.one
  two : 0 < S.two
  mul : 0 < S.mul

theorem high (hx : x < D₀ m p) : S.raw m p x = abovePrice m p x := ite_eq_left hx

@[simp] theorem zero (m p) : S.raw m p (D₀ m p) = 0 := by simp [raw]

@[simp] theorem c₁ (m p) : S.raw m p (C₁ m p) = -S.first := by
  have h := (neighbors m p).1
  rw [raw,ite_eq_right (by position_order),ite_eq_right (by position_order),ite_eq_left rfl]

@[simp] theorem c₂ (m p) : S.raw m p (C₂ m p) = -S.cost/2 := by
  obtain ⟨h1,h2,_⟩ := neighbors m p
  rw [raw,ite_eq_right (by position_order),ite_eq_right (by position_order),ite_eq_right (by position_order),ite_eq_left rfl]

theorem below (hx : low m p ≤ x) :
    S.raw m p x = -S.cost - ((x.val:ℚ) - (low m p).val) := by
  obtain ⟨h1,h2,h3⟩ := neighbors m p
  rw [raw,ite_eq_right (by position_order),ite_eq_right (by position_order),ite_eq_right (by position_order),
    ite_eq_right (by position_order)]

@[simp] theorem low_price (m p) : S.raw m p (low m p) = -S.cost := by
  rw [S.below le_rfl,sub_self,sub_zero]

theorem below_le (hx : low m p ≤ x) : S.raw m p x ≤ -S.cost := by
  rw [S.below hx]
  exact sub_le_self _ (sub_nonneg.mpr (by exact_mod_cast hx))

theorem base_zero (m p) : S.prices m p (D₀ m p) = 0 := by rw [prices,zero,mul_zero]

variable {S}
namespace Valid
variable (h : S.Valid)
include h

theorem pos : 0 < S.first :=
  div_pos (lt_min h.low (by have := h.two;have := h.low;positivity))
    (by have := h.one; positivity)

theorem first_bound :
    S.first < S.cost/2 ∧ S.one*S.first < S.cost ∧ S.one*S.first < S.two*S.cost/2 := by
  have h1 := h.one
  have h2 : S.first * (4*(S.one+1)) = min S.cost (S.two*S.cost/2) :=
    div_mul_cancel₀ _ (by positivity)
  have ht := mul_pos h.one h.pos
  have hl := h2.trans_le (min_le_left ..)
  have hu := h2.trans_le (min_le_right ..)
  refine ⟨?_,?_,?_⟩ <;> linarith [h.pos]

theorem neg (hx : D₀ m p < x) : S.raw m p x < 0 := by
  obtain ⟨h1,h2,h3⟩ := neighbors m p
  by_cases he : x = C₁ m p
  · rw [he,c₁]; exact neg_lt_zero.mpr h.pos
  by_cases he' : x = C₂ m p
  · rw [he',c₂]; linarith [h.low]
  exact (S.below_le (x := x) (by position_order)).trans_lt (neg_lt_zero.mpr h.low)

theorem anti (m p) : StrictAnti (S.raw m p) := by
  intro x y hxy
  obtain ⟨h1,h2,h3⟩ := neighbors m p
  rcases lt_trichotomy y (D₀ m p) with hy|hy|hy
  · rw [S.high hy,S.high (hxy.trans hy)]
    exact above_order _ _ hxy
  · rw [hy] at hxy ⊢
    rw [S.zero,S.high hxy];exact zero_lt_one.trans_le (above_price hxy).1
  rcases lt_trichotomy x (D₀ m p) with hx|hx|hx
  · rw [S.high hx];exact (h.neg hy).trans_le (zero_le_one.trans (above_price hx).1)
  · rw [hx,S.zero];exact h.neg hy
  by_cases he : y = C₁ m p
  · position_order
  by_cases he' : y = C₂ m p
  · rw [he',show x = C₁ m p by position_order,c₁,c₂]
    linarith [h.first_bound.1]
  have hy' : Memory.low m p ≤ y := by position_order
  by_cases ha : x = C₁ m p
  · rw [ha,c₁];linarith [S.below_le hy',h.first_bound.1,h.low]
  by_cases hb : x = C₂ m p
  · rw [hb,c₂];linarith [S.below_le hy',h.low]
  rw [S.below hy',S.below (x := x) (by position_order)]
  have hh : (x.val:ℚ) < y.val := by exact_mod_cast hxy
  linarith

theorem strict (m p) : StrictAnti (S.prices m p) :=
  fun _ _ hxy => mul_lt_mul_of_pos_left (h.anti m p hxy) h.mul

end Valid
end Scale
end Competing.Memory
