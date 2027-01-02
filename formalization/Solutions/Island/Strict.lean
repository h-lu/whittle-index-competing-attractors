module
public import Solutions.Island.Windows

/-! Strict separation for the same device, with exponent proportional to the implemented quota difference. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Function
open scoped Classical
namespace Competing

open Memory Memory.Node Colony Background
namespace Calendar.Island
variable {n d t s u a b j m : ℕ} {δ β η r : ℝ}

variable {P : Plan (2*n) (memory n)} {T N K : ℕ} {i : Bool}
  {z w : Film (2*n) (memory n) N}
local notation "R" => Colony.residue n d

variable {B : Board n} {ε : ℚ} {θ : Trim n}
local notation "A" => B.table.make ε θ
local notation "D" => (B.δ:ℝ)
local notation "qK" => Hardware.β (B.apparatus ε θ) ((K:ℝ)/N)

open Scale Noise Filter
variable {κ : ℝ}

namespace Scene
variable (h : Scene B ε θ κ η r)
include h

theorem strict :
    ∀ᶠ N : ℕ in atTop, ∀ K L : ℕ,
      |(B.apparatus ε θ).β ((L:ℝ)/N)| ≤ D/20 →
      ∀ x : ℝ, 0 < x → x ≤ 1 → 2 ≤ x*N → (K:ℝ)+2*(x*N) ≤ L →
      h.prob N K ≤ h.prob N L * E (-(x*rare D ε/3)) N := by
  filter_upwards [h.bounds] with N he
  intro K L hq x hx hl hn hk
  exact Colony.strict h.legal _ (isolated h.built 0) hx hl hn hk
    (h.rates.pos.trans h.rates.sparse).le (he L hq).2

theorem reverse (x : ℝ) (hx : 0 < x) (hl : x ≤ 1) :
    ∀ᶠ N : ℕ in atTop, ∀ K : ℕ, K ≤ N →
      |(B.apparatus ε θ).β ((K:ℝ)/N)| ≤ D/20 → 1/2+x ≤ (K:ℝ)/N →
      h.prob N (N-K) ≤ h.prob N K * E (-(x*rare D ε/3)) N := by
  filter_upwards [h.strict,eventually_gt_atTop 0,
    ((tendsto_natCast_atTop_atTop.const_mul_atTop hx).eventually (eventually_ge_atTop 2))]
    with N he hn hs
  intro K hk hq hgap
  apply he (N-K) K hq x hx hl hs
  rw [Nat.cast_sub hk]
  linarith [(le_div_iff₀ (Nat.cast_pos.mpr hn)).mp hgap]

theorem down (N K) (hk : K ≤ N) :
    let b := warm n + raw n D ε N
    (reel h.legal N b).pr (Noise.alarm A (Colony.residue n 0) (warm n) b true K) =
      h.prob N (N-K) :=
  (Colony.reflection h.legal (a := warm n) (b := warm n + raw n D ε N)
    (consistent h.built 0) (Paired.initial _ _ false) (Nat.sub_add_cancel hk) le_rfl).symm

end Scene

end Calendar.Island
end Competing
