module
public import Solutions.Gaussian.Equality
public import Mathlib.MeasureTheory.Measure.Portmanteau

/-! A strict sign persists on bounded open sets of nearly full sign probability, with a uniform positive margin. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Function
open scoped Classical
namespace Competing

open MeasureTheory ProbabilityTheory Set Filter Topology Real
namespace Gauss
variable {S : Mat 2} {u : ℝ} {k : ℕ} {C : Construction k}

variable {ν : ℕ → ProbabilityMeasure (V 2)} {ρ : ProbabilityMeasure (V 2)}
  {g : V 2 → ℝ} {p δ : ℝ}

theorem open_bound (h : Tendsto ν atTop (𝓝 ρ)) {A : Set (V 2)} (ha : IsOpen A)
    (hp : p < (ρ : Measure (V 2)).real A) :
    ∀ᶠ n in atTop, p < (ν n : Measure (V 2)).real A := by
  by_cases he : 0 ≤ p
  · have hv := (ENNReal.ofReal_lt_iff_lt_toReal he (measure_ne_top (ρ : Measure (V 2)) A)).mpr hp
    refine (eventually_lt_of_lt_liminf (hv.trans_le
      (ProbabilityMeasure.le_liminf_measure_open_of_tendsto h ha))).mono fun n hn =>
        (ENNReal.ofReal_lt_iff_lt_toReal he (measure_ne_top _ _)).mp hn
  exact Eventually.of_forall fun n => lt_of_lt_of_le (not_le.mp he) measureReal_nonneg

def robust (g : V 2 → ℝ) (δ : ℝ) := {x : V 2 | δ*(1+‖x‖) < g x}

theorem robust_open (hg : Continuous g) (δ) : IsOpen (robust g δ) :=
  isOpen_lt (by fun_prop) hg

theorem robust_union (g : V 2 → ℝ) :
    (⋃ i : ℕ, robust g (1/((i:ℝ)+1))) = {x | 0 < g x} := by
  ext x
  rw [mem_iUnion]
  constructor
  · rintro ⟨i,hi⟩
    exact lt_trans (by positivity) (show 1/((i:ℝ)+1)*(1+‖x‖) < g x from hi)
  intro hx
  change 0 < g x at hx
  obtain ⟨n,hn⟩ := exists_nat_gt ((1+‖x‖)/g x)
  refine ⟨n,?_⟩
  change 1/((n:ℝ)+1)*(1+‖x‖) < g x
  rw [one_div,inv_mul_lt_iff₀ (by positivity)]
  nlinarith [(div_lt_iff₀ hx).mp hn]

theorem choose_margin (h : Tendsto ν atTop (𝓝 ρ)) (hg : Continuous g)
    (hp : p < (ρ : Measure (V 2)).real {x | 0 < g x}) :
    ∃ δ > 0, ∀ᶠ n in atTop, p < (ν n : Measure (V 2)).real (robust g δ) := by
  have hm : Monotone (fun i : ℕ => robust g (1/((i:ℝ)+1))) := by
    intro i j hij x hx
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      (one_div_le_one_div_of_le (by positivity : 0 < (i:ℝ)+1)
        (add_le_add_left (Nat.cast_le.mpr hij) 1)) (by positivity)) hx
  have hu := tendsto_measure_iUnion_atTop (μ := (ρ : Measure (V 2))) hm
  rw [robust_union] at hu
  obtain ⟨i,hi⟩ := ((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp hu
    |>.eventually_const_lt hp).exists
  exact ⟨_,by positivity,open_bound h (robust_open hg _) hi⟩

end Gauss
end Competing
