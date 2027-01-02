module
public import Solutions.Split.Bias

/-! One-step contraction toward a feasible occupation. The strict
positivity bound is shared by every randomized single-arm rule. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter Topology Finset Real
open scoped Classical
namespace Competing
open Support Concentration
variable {d : ℕ} {D : Arm d} {A : RationalArm d} {b : Budget} {w : Occupation d} {ε : ℝ}

theorem Arm.positive.floor (hP : D.positive) (hD : D.Stochastic) :
    ∃ e : ℝ, 0 < e ∧ ∀ σ i j, e ≤ (mixed hD σ).P i j := by
  let i₀ : State d := ⟨0,hD.1⟩
  let F := fun z : State d × Bool × State d => D.P z.2.1 z.1 z.2.2
  obtain ⟨x,_,hx⟩ := exists_min_image univ F ⟨(i₀,false,i₀),mem_univ _⟩
  refine ⟨F x,hP x.1 x.2.1 x.2.2,fun σ i j => ?_⟩
  have hh (a : Bool) : (σ i a).toReal * F x ≤ (σ i a).toReal * D.P a i j :=
    mul_le_mul_of_nonneg_left (hx (i,a,j) (mem_univ _)) ENNReal.toReal_nonneg
  have h := sum_le_sum (s := univ) fun a _ => hh a
  rw [← sum_mul,pmf_total,one_mul] at h
  exact h

namespace Comparison
def distance (w : Occupation d) (x : Pop d b) := ∑ i, missing w x i

theorem distance_nonneg (w : Occupation d) (x : Pop d b) : 0 ≤ distance w x :=
  sum_nonneg fun _ _ => missing_nonneg ..

theorem distance_le (hw : D.feasibleLP b.alpha w) (x : Pop d b) : distance w x ≤ 1 := by
  refine (sum_le_sum (s := univ) (fun i _ => ?_)).trans_eq hw.2.2.1
  exact sub_le_self _ (le_min (sum_nonneg fun _ _ => hw.1 i _) ((counts_valid x).simplex.1 i))

theorem distance_eq (hw : D.feasibleLP b.alpha w) (x : Pop d b) :
    distance w x = tv (Cell.pt (cellOf x)) (marg w) := by
  let X := proportions b (counts x)
  have he (i) : |X i - marg w i| = 2 * missing w x i + (X i - marg w i) := by
    unfold missing
    change _ = 2*(marg w i - min (marg w i) (X i)) + _
    rcases le_total (marg w i) (X i) with h|h
    · rw [min_eq_left h,abs_of_nonneg (sub_nonneg.mpr h)]
      ring
    rw [min_eq_right h,abs_of_nonpos (sub_nonpos.mpr h)]
    ring
  change _ = (∑ i, |X i - marg w i|)/2
  have hm : ∑ i, X i = 1 := (counts_valid x).simplex.2
  have hm' : ∑ i, marg w i = 1 := hw.simplex.2
  simp only [he,sum_add_distrib,sum_sub_distrib,← mul_sum,hm,hm',distance]
  ring

theorem tracks_bound (hD : D.Stochastic) (hw : D.feasibleLP b.alpha w)
    {σ : OneRule d} {x : Pop d b} {u : Move b} (ht : Tracks w σ x u)
    (he : ∀ i j, ε ≤ (Arm.mixed hD σ).P i j) :
    ∑ y, D.step x u y * distance w y ≤ distance w x * (1-ε) + noise d / √b.N := by
  let : Nonempty (State d) := ⟨⟨0,hD.1⟩⟩
  let Q := Arm.mixed hD σ
  have he' : ∀ i j, ε ≤ (Q.mat^1) i j := by rw [pow_one]; exact he
  have hy (y : Pop d b) :
      distance w y ≤ distance w x * (1-ε) + ∑ j, shock D x u y j := by
    have hv := Q.omit_step 0 (missing w x) (missing w y) (shock D x u y)
      (shock_nonneg D x u y) (advance hD hw ht y)
    exact (Q.omit_zero _ (missing_zero hw y)).trans (hv.trans
      (add_le_add_left (Q.omit_end he' (missing_nonneg w x)) _))
  refine (sum_le_sum (s := univ) fun y _ => mul_le_mul_of_nonneg_left
    (hy y) (Arm.step_nonneg hD x u y)).trans ?_
  simp only [mul_add,sum_add_distrib,← sum_mul,Arm.step_total hD,one_mul]
  exact add_le_add_right (shock_bound hD x u) _

theorem steer (hD : D.Stochastic) (hw : D.feasibleLP b.alpha w)
    (he : ∀ σ i j, ε ≤ (Arm.mixed hD σ).P i j) (x : Pop d b) :
    ∃ u, ∑ y, D.step x u y * distance w y ≤ distance w x * (1-ε) + noise d / √b.N := by
  obtain ⟨σ,hσ⟩ := Arm.feasible_implements hw
  obtain ⟨u,hu⟩ := rounded hw hσ x
  exact ⟨u,tracks_bound hD hw (σ := σ) hu (he σ)⟩

end Comparison
end Competing
