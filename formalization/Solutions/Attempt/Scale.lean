module
public import Solutions.Attempt.Lengths

/-! The short horizon fits under the reliability ceiling. Its error estimates are uniform over the whole exponential interval of possible exit probabilities. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Function
open scoped Classical
namespace Competing

open Memory Memory.Node Colony
open Background Noise
namespace Attempt
variable {m p N K t u : ℕ} {P : Plan m p}

variable {a b s j l d : ℕ} {init : Bool} {R Q : ℕ → Prop} {x : Row m p N} {z w : Film m p N}

open Calendar Island
variable {n T : ℕ} {B : Board n} {ε : ℚ} {θ : Trim n} {κ η r : ℝ}
local notation "A" => B.table.make ε θ
local notation "D" => (B.δ:ℝ)
local notation "W" => raw n D ε N
local notation "R₀" => Colony.residue n d

variable {e : Film (2*n) (memory n) N}
local notation "X" => probe A d a init K e
local notation "Y" => probe A d b init K e
local notation "π₁" => policy (m := 2*n) (p := memory n) (N := N) R₀ a init K
local notation "π₂" => policy (m := 2*n) (p := memory n) (N := N) R₀ b init K

variable {H g k : ℕ} {F : Finset ℕ}
open Scale
variable (h : Scene B ε θ κ η r)
local notation "μ" => reel h.legal N T
local notation "ρ" => h.prob N (ite (init = true) (N-K) K)
local notation "ℓ" => period n
local notation "G" => Scale.guard D ε N
local notation "ζ" => (2*fade A ((D/100)^2/4) N)

namespace Short
open Scale Filter
variable {v c : ℝ}
local notation "x₀" => unit N
local notation "w₀" => waitRate κ ε
local notation "r₀" => rare D ε
local notation "j₀" => blocks N v
local notation "H₀" => horizon n D ε N v

structure Sound (B : Board n) (ε : ℚ) (θ : Trim n) (κ η r : ℝ) (N : ℕ) : Prop where
  sizes : Sized (B.table.make ε θ) (B.δ:ℝ) κ η r N
  mesh : ∀ v : ℝ, E (-(waitRate κ ε)) N ≤ v → v ≤ E (-(rare (B.δ:ℝ) ε)) N →
    ∀ T : ℕ, (T:ℝ) ≤ E (2*(waitRate κ ε)) N → Mesh (unit N) v (raw n B.δ ε N) (Scale.guard B.δ ε N) (warm n) (blocks N v)
      (2*fade (B.table.make ε θ) (((B.δ:ℝ)/100)^2/4) N) (failure (B.table.make ε θ) η N T)
  basic : E (-(3/2*(waitRate κ ε))) N ≤ (unit N)^2
  stalls : ∀ T : ℕ, (T:ℝ) ≤ E (2*(waitRate κ ε)) N →
    ℓ * (2 * ((↑(T+1) : ℝ) * E (-(20*(waitRate κ ε))) N)) ≤ (unit N)^2

include h

theorem fail_cost :
    ∀ᶠ N in atTop, E (-(3/2*w₀)) N ≤ unit N * E (-w₀) N :=
  floorUnit.mul (Lower.exp (-w₀)) (by linarith [h.rates.pos,h.rates.less])

theorem stall_cost :
    ∀ᶠ N in atTop, ∀ T : ℕ, (T:ℝ) ≤ E (2*w₀) N →
    ℓ * (2 * ((↑(T+1) : ℝ) * E (-(20*w₀)) N)) ≤ (unit N)^2 := by
  have hp : 0 < w₀ := by linarith [h.rates.pos,h.rates.less]
  have ht := (Upper.exp (2*w₀)).add ((Upper.const zero_le_one).lift (by positivity))
  have he := (Upper.const (Nat.cast_nonneg (α := ℝ) ℓ)).mul
    ((Upper.const (show (0:ℝ) ≤ 2 by norm_num)).mul (ht.mul (Upper.exp (-(20*w₀)))))
  filter_upwards [he.lt (floorUnit.pow 2) (by norm_num;linarith)] with N hv T ht'
  push_cast
  exact le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (add_le_add_left ht' _) (Scale.pos ..).le)
      (by norm_num)) (by positivity)) hv.le

theorem flank_cost : ∀ᶠ N in atTop, (raw n D ε N:ℝ)^2 *
    (2*fade A ((D/100)^2/4) N) ≤ (unit N)^2 := by
  have hh := (h.raw_upper.pow 2).mul (Scale.coins A ((D/100)^2/4))
  have he : (A).ε = ε := rfl
  rw [he] at hh
  apply (hh.lt (floorUnit.pow 2) ?_).mono
  · exact fun _ h' => h'.le
  have hp := h.rates.pos
  unfold speed at *
  push_cast;linarith

theorem sound : ∀ᶠ N in atTop, Sound B ε θ κ η r N := by
  have hp := h.rates.pos
  have hq : 0 < w₀ := by linarith [h.rates.less]
  filter_upwards [h.sizes,small (by linarith [h.rates.sparse] : -r₀ < 0) 2,narrow h,
    fail_cost h,flank_cost h,stall_cost h,small (by linarith : -(3/2*w₀) < 0) 2]
    with N hs hr hn hf hc ht hb
  refine ⟨hs,?_,hb,ht⟩
  intro v hv hl T hT
  have hx := unit_pos hs.large
  have hh := (Scale.pos ..).trans_le hv
  have h₁ : 1 ≤ (raw n D ε N:ℝ) := by
    exact_mod_cast (Nat.succ_le_iff.mpr ((Nat.zero_le _).trans_lt hn.1))
  refine ⟨hx,unit_le hs.large,hh,hl.trans hr,h₁,by positivity,by positivity,
    Nat.cast_lt.mpr hn.1,hn.2,by positivity,many hh,few hs.large hh,
    by unfold fade;positivity,hc,?_⟩
  exact (le_add_of_nonneg_right
    (show 0 ≤ (T:ℝ)*(2*fade A (κ^2/4) N) by unfold fade;positivity)).trans
    ((hs.quality T hT).trans (hf.trans (mul_le_mul_of_nonneg_left hv hx.le)))

end Short

end Attempt
end Competing
