module
public import Solutions.Scale.Horizon

/-! A common size threshold for all quotas, phases, starting dates and the two directions. -/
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

theorem misses (M : ℝ) :
    ∀ᶠ N in atTop, ∃ j : ℕ, j*Island.length n δ r ≤ guard δ P.ε N ∧
      (1-cost P N r (Island.length n δ r))^j ≤ E (-M) N := by
  let l := Island.length n δ r
  let g := guard δ P.ε
  have hp : 0 < (l:ℝ) := by
    have := block_pos n
    unfold l Island.length duration;positivity
  have hg := ((Lower.const (inv_pos.mpr hp)).mul h.guard_lower).floor (by linarith [h.pos])
  have hf := trial P _ _ h.small_cost
  have hx := hf.missed (Eventually.of_forall fun _ => cost_le ..) hg
    (by have := h.pos;unfold speed at *;linarith) M
  filter_upwards [hx] with N hh
  refine ⟨_,?_,hh⟩
  have hu := Nat.floor_le (show 0 ≤ (l:ℝ)⁻¹ * g N by positivity)
  have hh := mul_le_mul_of_nonneg_right hu hp.le
  rw [show (l:ℝ)⁻¹ * g N * l = g N by field_simp] at hh
  exact_mod_cast hh
end Rates

structure Sized (P : Plan (2*n) (memory n)) (δ κ η r : ℝ) (N : ℕ) : Prop where
  rates : Rates n δ κ P.ε η r
  large : 0 < N
  quality : ∀ T : ℕ, (T:ℝ) ≤ E (2*waitRate κ P.ε) N →
    Island.failure P η N T + T*(2*fade P (κ^2/4) N) ≤ E (-(3/2*waitRate κ P.ε)) N
  ordinary : E (2*speed δ P.ε) N * (2*fade P ((δ/100)^2/4) N) ≤ E (-(100*speed δ P.ε)) N
  first : E (2*speed δ P.ε) N * (2*fade P ((3*δ/4)^2/4) N) ≤ 1/2 * E (-(rare δ P.ε)) N
  force : 2 * E (-(waitRate κ P.ε)) N ≤ cost P N δ (duration n δ)
  minor : E (-(3/2*waitRate κ P.ε)) N ≤ 1/2 * E (-(rare δ P.ε)) N
  cheap : 2*fade P (δ^2/4) N ≤ 1/2
  easy : 2*fade P (r^2/4) N ≤ 1/2
  misses : ∃ j : ℕ, j*Island.length n δ r ≤ guard δ P.ε N ∧
      (1-cost P N r (Island.length n δ r))^j ≤ E (-(20*waitRate κ P.ε)) N

theorem Rates.sized (h : Rates n δ κ P.ε η r) :
    ∀ᶠ N in atTop, Sized P δ κ η r N := by
  have hp : 0 < P.ε := Rat.cast_pos.mp h.eps
  filter_upwards [eventually_gt_atTop 0,h.horizons,h.ordinary,h.first_coin,h.force,h.negligible,
    small_coins hp h.delta.1,small_coins hp h.tiny.pos,h.misses (20*waitRate κ P.ε)]
    with N h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉
  exact ⟨h,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉⟩

end Scale
end Competing
