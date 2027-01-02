/-
Adapted from Haibo Lu, Whittle singular equilibrium (2026), Apache-2.0.
See licenses/Whittle-NOTICE.txt, licenses/Whittle-Apache-2.0.txt and reports/reuse.tsv.
Changes for competing attractors: selected excerpts, imports, namespaces and names.
-/
module
public import Solutions.Reuse.ProductConcentration

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Competing

open Finset Real
namespace Concentration
variable {d : ℕ} {b : Budget} {D : Arm d}

def rate (d : ℕ) := 1 / (4 * (d:ℝ))
def bound (d : ℕ) := d * squareBound

theorem rate_pos (h : 0 < d) : 0 < rate d := by unfold rate; positivity
theorem bound_pos (h : 0 < d) : 0 < bound d := mul_pos (by positivity) squareBound_pos

theorem vector_bound (h : 0 < d) (b : Budget) (z : V d) :
    exp (rate d * b.N * ‖z‖^2) ≤ ∑ k, exp ((√b.N * z k)^2 / 4) := by
  obtain ⟨k,hk,hmax⟩ := exists_max_image univ (fun k => (z k)^2)
    ⟨⟨0,h⟩,mem_univ _⟩
  apply le_trans _ (single_le_sum (f := fun k => exp ((√b.N * z k)^2 / 4))
    (fun k _ => (exp_pos _).le) hk)
  rw [exp_le_exp,mul_pow,sq_sqrt b.N_real.le]
  have hz : ‖z‖^2 ≤ d * (z k)^2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simpa [State] using univ.sum_le_card_nsmul (fun j => (z j)^2) ((z k)^2) hmax
  have he := mul_le_mul_of_nonneg_left hz (mul_nonneg (rate_pos h).le b.N_real.le)
  exact he.trans_eq (by unfold rate; field_simp)

theorem step_bound (hD : D.Stochastic) (x : Pop d b) (a : Move b) :
    ∑ y, D.step x a y *
      exp (rate d * b.N * ‖proportions b (counts y) - center D x a‖^2) ≤ bound d := by
  let z := fun y : Pop d b => proportions b (counts y) - center D x a
  refine (sum_le_sum (s := univ) fun y _ =>
    mul_le_mul_of_nonneg_left (vector_bound hD.1 b (z y)) (Arm.step_nonneg hD x a y)).trans ?_
  simp only [mul_sum]
  rw [sum_comm]
  have hk (k) := square_mgf (Arm.step_nonneg hD x a)
    (x := fun y => √b.N * z y k) (coord_mgf hD x a k)
  exact (sum_le_sum (s := univ) fun k _ => hk k).trans_eq (by simp [State,bound])

end Concentration

end Competing
