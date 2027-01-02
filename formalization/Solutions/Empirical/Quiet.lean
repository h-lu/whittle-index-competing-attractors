module
public import Solutions.Empirical.Dominate
public import Solutions.Island.Windows

/-! Long-interval reliability holds uniformly for all path starts and all Whittle cutoffs. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Function
open scoped Classical
namespace Competing

open Memory Memory.Node Colony
open Background
namespace Empirical
variable {m p N K t u : ℕ} {P : Plan m p}

variable {b : Budget} {η : ℝ}

open Calendar
variable {n a d T : ℕ} {κ : ℝ} {B : Board n} {ε : ℚ} {θ : Trim n}
  {x : Row (2*n) (memory n) b.N}
  {z : Film (2*n) (memory n) b.N}
local notation "A" => B.table.make ε θ
local notation "D" => (B.δ:ℝ)
local notation "β₀" => Hardware.β (B.apparatus ε θ) b.alpha
local notation "X" => actual A b x z
local notation "Vₜ" => v A b x z
local notation "Yₜ" => y A b x z

open Noise Scale Filter
variable {r : ℝ}

theorem failure {N : ℕ} (h : Island.Scene B ε θ κ η r) (hs : Sized A D κ η r N)
    (ht : (T:ℝ) ≤ E (2*waitRate κ ε) N) :
    (reel h.legal N T).pr (fun z => ¬calm A κ η T z) ≤ E (-(3/2*waitRate κ ε)) N := by
  have he : (A).ε = ε := rfl
  have hq := hs.quality T
  rw [he] at hq
  refine le_trans (Chance.cover _ (q := fun z => ¬Good A η T z)
    (r := fun z => ∃ t, 0+1 ≤ t ∧ t < 0+1+T ∧ κ ≤ |Z A z t|) ?_)
    (le_trans (add_le_add ?_ ?_) (hq ht))
  · intro z hz
    refine or_iff_not_imp_left.mpr fun hg => ?_
    unfold calm at hz
    push Not at hz
    obtain ⟨t,hu,hv,hw⟩ := hz (not_not.mp hg)
    exact ⟨t,hu,by omega,hw.le⟩
  · exact Background.fail h.legal h.built.valid.bound
      ⟨h.rates.eta.le,by linarith [h.error,h.built.valid.delta.2]⟩ _ _
  have hv : 0 < κ := h.rates.delta.1.trans h.rates.kappa
  have hp : (ε:ℝ) ≤ 1 := by
    have h₁ : 0 < (1-64*ε:ℚ) := h.built.slow.survive
    have := Rat.cast_pos (K := ℝ) |>.mpr h₁
    push_cast at this;linarith
  exact outside h.legal hs.large (by omega)
    ⟨mul_nonneg hv.le h.rates.eps.le,(mul_le_of_le_one_right hv.le hp).trans h.ceiling⟩

end Empirical
end Competing
