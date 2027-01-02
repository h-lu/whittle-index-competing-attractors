module
public import Solutions.Chance.Events
public import Mathlib.Analysis.MeanInequalities

/-! Equal exponent Hölder for the marginal bounds used in the label projection. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Function
open scoped Classical
namespace Competing
namespace Chance
variable {X Y Z I J : Type}

variable (μ : Chance X) {f : X → ℝ} {g : I → X → ℝ} {s : Finset I}

theorem geometric (hk : 0 < s.card) (hf : ∀ x, 0 ≤ f x)
    (hg : ∀ i ∈ s, ∀ x, f x ≤ g i x)
    {r : ℝ} (hr : 0 ≤ r) (hb : ∀ x, f x ^ s.card ≤ (∏ i ∈ s, g i x) * r) :
    μ.E f ^ s.card ≤ (∏ i ∈ s, μ.E (g i)) * r := by
  have h₀ := μ.lower hf
  have ha (i) (hi : i ∈ s) : μ.E f ≤ μ.E (g i) := μ.mono (hg i hi)
  rcases h₀.eq_or_lt with he|he
  · rw [← he,zero_pow hk.ne']
    exact mul_nonneg (prod_nonneg fun i hi => h₀.trans (ha _ hi)) hr
  rcases hr.eq_or_lt with rfl|hr
  · have hn : μ.E f ≤ 0 := μ.upper fun x => by
      have hh := hb x
      rw [mul_zero,← zero_pow hk.ne'] at hh
      exact (pow_le_pow_iff_left₀ (hf x) le_rfl hk.ne').mp hh
    exact (he.not_ge hn).elim
  have h₁ (i) (hi : i ∈ s) : 0 < μ.E (g i) := he.trans_le (ha i hi)
  have h₂ : (0:ℝ) < s.card := by exact_mod_cast hk
  let A := (∏ i ∈ s, μ.E (g i)) * r
  have hA : 0 < A := mul_pos (prod_pos h₁) hr
  let B := A ^ (s.card:ℝ)⁻¹
  have hB : 0 < B := Real.rpow_pos_of_pos hA _
  have hp : B ^ s.card = A := Real.rpow_inv_natCast_pow hA.le hk.ne'
  have lt (x) : f x / B ≤ (∑ i ∈ s, g i x / μ.E (g i)) / s.card := by
    have hv (i) (hi : i ∈ s) : 0 ≤ g i x / μ.E (g i) :=
      div_nonneg ((hf x).trans (hg i hi x)) (h₁ i hi).le
    apply le_trans _ (show (∏ i ∈ s, g i x / μ.E (g i)) ^ (s.card:ℝ)⁻¹ ≤ _ from by
      simpa only [Real.rpow_one,sum_const,nsmul_eq_mul,mul_one,one_mul] using
        Real.geom_mean_le_arith_mean s (fun _ => 1) (fun i => g i x / μ.E (g i))
          (fun _ _ => zero_le_one) (by simpa using h₂) hv)
    have hh := prod_nonneg hv
    rw [← pow_le_pow_iff_left₀ (div_nonneg (hf x) hB.le) (Real.rpow_nonneg hh _) hk.ne',
      Real.rpow_inv_natCast_pow hh hk.ne',div_pow,hp,prod_div_distrib]
    exact (div_le_div_of_nonneg_right (hb x) hA.le).trans_eq (mul_div_mul_right _ _ hr.ne')
  have hl := μ.mono lt
  rw [μ.div,μ.div,μ.sum,sum_congr (s₂ := s) (g := fun _ => 1) rfl
    (fun i hi => (μ.div (g i) _).trans (div_self (h₁ i hi).ne')),
    sum_const,nsmul_eq_mul,mul_one,div_self h₂.ne',div_le_one hB] at hl
  exact (pow_le_pow_left₀ h₀ hl _).trans_eq hp

end Chance
end Competing
