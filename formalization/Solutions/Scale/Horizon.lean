module
public import Solutions.Scale.Rates

/-! The error budget on a long horizon and on a moving short interval. All exponents use one ε. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Function
open scoped Classical
namespace Competing

open Filter Topology Real
namespace Scale
variable {c d e r s : ℝ} {f g : ℕ → ℝ} {N : ℕ}

open Background Noise Memory Calendar
variable {m n p : ℕ} {η δ κ : ℝ} {P : Plan (2*n) (memory n)} {T : ℕ → ℕ}

open Island
namespace Rates
variable (h : Rates n δ κ (P.ε:ℝ) η r)
include h

theorem fail {T : ℕ → ℕ} (ht : Upper (fun N => (T N:ℝ)) (2*waitRate κ P.ε)) :
    Upper (fun N => failure P η N (T N)) (-(14*waitRate κ P.ε)) :=
  (background P η ht).lift (by linarith [h.stable])

theorem budget_pos : 0 < waitRate κ P.ε := by linarith [h.pos,h.less]

theorem horizons : ∀ᶠ N in atTop, ∀ T : ℕ, (T:ℝ) ≤ E (2*waitRate κ P.ε) N →
    failure P η N T + T*(2*fade P (κ^2/4) N) ≤ E (-(3/2*waitRate κ P.ε)) N := by
  let c := waitRate κ P.ε
  let T := fun N => ⌈E (2*c) N⌉₊
  have ht : Upper (fun N => (T N:ℝ)) (2*c) :=
    (Upper.exp _).ceil (by have := h.budget_pos;unfold c;positivity)
  have he := (h.fail ht).lift (show -(14*c) ≤ -(2*c) by unfold c;linarith [h.budget_pos])
  have hl := (ht.mul (coins P (κ^2/4))).lift
    (show 2*c + -(κ^2/4)*P.ε^2 ≤ -(2*c) by unfold c waitRate;linarith)
  filter_upwards [(he.add hl).bound (show -(2*c) < -(3/2*c) by unfold c;linarith [h.budget_pos])]
    with N hN t ht'
  have hh := ht'.trans (Nat.le_ceil _)
  exact le_trans (add_le_add (mul_le_mul_of_nonneg_right hh (by unfold loss errorBound;positivity))
    (mul_le_mul_of_nonneg_right hh (by unfold fade;positivity))) hN

theorem ordinary :
    ∀ᶠ N in atTop, E (2*speed δ P.ε) N * (2*fade P ((δ/100)^2/4) N) ≤ E (-(100*speed δ P.ε)) N := by
  apply ((Upper.exp _).mul (coins P _)).bound
  have hh : 0 < δ^2*(P.ε:ℝ)^2 := mul_pos (pow_pos h.delta.1 _) (pow_pos h.eps _)
  unfold speed;linarith

theorem first_coin :
    ∀ᶠ N in atTop, E (2*speed δ P.ε) N * (2*fade P ((3*δ/4)^2/4) N) ≤
       1/2 * E (-(rare δ P.ε)) N := by
  refine Eventually.mono (((Upper.exp _).mul (coins P _)).lt
    ((Lower.const (show (0:ℝ) < 1/2 by norm_num)).mul (Lower.exp _)) ?_) (fun _ h => h.le)
  have hh : 0 < δ^2*(P.ε:ℝ)^2 := mul_pos (pow_pos h.delta.1 _) (pow_pos h.eps _)
  unfold speed rare;linarith

theorem force :
    ∀ᶠ N in atTop, 2 * E (-(waitRate κ P.ε)) N ≤ cost P N δ (duration n δ) := by
  have hl := trial P _ _ h.drift_cost
  refine Eventually.mono (((Upper.const (show (0:ℝ) ≤ 2 by norm_num)).mul
    (Upper.exp _)).lt hl ?_) (fun _ h => h.le)
  have := h.budget_pos;unfold waitRate at *;linarith

theorem negligible :
    ∀ᶠ N in atTop, E (-(3/2*waitRate κ P.ε)) N ≤ 1/2 * E (-(rare δ P.ε)) N := by
  exact ((Upper.exp _).lt ((Lower.const (show (0:ℝ) < 1/2 by norm_num)).mul
    (Lower.exp _)) (by linarith [h.fast,h.budget_pos])).mono fun _ hh => hh.le

end Rates

end Scale
end Competing
