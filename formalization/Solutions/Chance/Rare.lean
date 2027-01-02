module
public import Solutions.Chance.Chernoff
public import Solutions.Chance.Batch

/-! A simultaneous sum bound at the reset scale. The observable may
depend on the label and need not be a Bernoulli variable. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Function
open scoped Classical
namespace Competing
namespace Chance
variable {X Y Z I J : Type}

open Real
variable {D r ε η : ℝ} {μ : Chance X} {f : X → ℝ}

theorem rare_moment (hD : 0 < D) (hf : ∀ z, |f z| ≤ D) (hp : μ.pr (fun z => f z ≠ 0) ≤ r) :
    μ.E (fun z => ((f z - μ.E f)/D)^2) ≤ r := by
  have hv : μ.E (fun z => f z^2) ≤ μ.pr (fun z => f z ≠ 0) * D^2 := by
    rw [pr,← right]
    refine μ.mono fun z => ?_
    by_cases hz : f z = 0
    · simp [hz]
    rw [yes hz,one_mul]
    exact sq_le_sq.mpr ((hf z).trans (le_abs_self _))
  simp only [div_pow,div,sub_sq,add,sub,right,mul,const]
  rw [div_le_iff₀ (by positivity)]
  linarith [sq_nonneg (μ.E f),hv.trans (mul_le_mul_of_nonneg_right hp (sq_nonneg _))]

def rate (D r η : ℝ) := (η/D)^2/(4*r)

theorem rare [Fintype I] (ν : I → Chance X) (g : I → X → ℝ)
    (hD : 1 ≤ D) (hr : 1 ≤ r) (he : 0 < ε) (ha : η ∈ Set.Icc (0:ℝ) 1)
    (hf : ∀ i z, |g i z| ≤ D)
    (hp : ∀ i, (ν i).pr (fun z => g i z ≠ 0) ≤ r*ε) :
    (batch ν).pr (fun y => η*ε*Fintype.card I ≤
      |∑ i, (g i (y i) - (ν i).E (g i))|) ≤ 2*exp (-(rate D r η*ε)*Fintype.card I) := by
  have hd : 0 < D := by linarith
  have hh : 0 < r := by linarith
  have hl : η*ε / D ≤ r*ε := by
    have hm : η ≤ D*r := ha.2.trans (one_le_mul_of_one_le_of_one_le hD hr)
    rw [div_le_iff₀ hd];linarith [mul_le_mul_of_nonneg_right hm he.le]
  have hu := tails ν univ (fun i => (ν i).point) (mul_pos hh he)
    (div_nonneg (mul_nonneg ha.1 he.le) hd.le) hl
    (g := fun i z => (g i z - (ν i).E (g i))/D)
    (fun i _ z => by
      rw [abs_div,abs_of_pos hd,div_le_iff₀ hd]
      have hm := (norm (ν i) (g i)).trans ((ν i).upper (hf i))
      exact (abs_sub _ _).trans (by linarith [hf i z]))
    (fun _ _ => by rw [div,sub,const,sub_self,zero_div])
    (fun i _ => rare_moment hd (hf i) (hp i))
  rw [card_univ,all,show (η*ε/D)^2/(4*(r*ε)) = rate D r η * ε by
    unfold rate;field_simp] at hu
  refine le_trans (incl _ fun y hy => ?_) hu
  rw [← sum_div,abs_div,abs_of_pos hd,div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right hy hd.le

end Chance
end Competing
