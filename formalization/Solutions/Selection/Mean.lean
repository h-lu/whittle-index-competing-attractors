module
public import Solutions.Selection.Machine
public import Solutions.Theorem2_1

/-! Count averages, their two exact reward formulas and one-step
invariance errors for Lipschitz tests. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Filter Topology Real
open scoped Classical NNReal
namespace Competing
open Comparison Concentration
variable {d : ℕ} {D : Arm d} {b : Budget} {B : Sizes} {q : ℝ}

theorem mean_abs {X : Type*} [Fintype X] {p : X → ℝ} (hp : ∀ x, 0 ≤ p x)
    {f : X → ℝ} : |∑ x, p x * f x| ≤ ∑ x, p x * |f x| := by
  simpa only [abs_mul,abs_of_nonneg (hp _)] using abs_sum_le_sum_abs (fun x => p x * f x) univ

theorem mean_upper {X : Type*} [Fintype X] {p : X → ℝ} (hp : ∀ x, 0 ≤ p x)
    (ht : ∑ x, p x = 1) {f : X → ℝ} {a : ℝ} (h : ∀ x, f x ≤ a) : ∑ x, p x * f x ≤ a :=
  (sum_le_sum (s := univ) fun x _ => mul_le_mul_of_nonneg_left (h x) (hp x)).trans_eq
    (by rw [← sum_mul,ht,one_mul])

theorem mean_abs_le {X : Type*} [Fintype X] {p : X → ℝ} (hp : ∀ x, 0 ≤ p x)
    (ht : ∑ x, p x = 1) {f : X → ℝ} {a : ℝ} (h : ∀ x, |f x| ≤ a) :
    |∑ x, p x * f x| ≤ a := (mean_abs hp).trans (mean_upper hp ht h)

theorem norm_noise (hD : D.Stochastic) (x : Pop d b) (a : Move b) :
    ∑ y, D.step x a y * ‖proportions b (counts y) - center D x a‖ ≤ noise d / √b.N := by
  refine le_trans (sum_le_sum fun y _ => mul_le_mul_of_nonneg_left ?_ (Arm.step_nonneg hD x a y))
    (shock_bound hD x a)
  exact (norm_le_l1 _).trans (sum_le_sum fun j _ => le_add_of_nonneg_left (by positivity))

namespace Arm

def mean (D : Arm d) (ι : Initial d b) (f : V d → ℝ) :=
  ∑ i : Cell d b, D.massAt ι i * f (Cell.pt i)

theorem mean_sub (D : Arm d) (ι : Initial d b) (f g : V d → ℝ) :
    D.mean ι f - D.mean ι g = D.mean ι (fun x => f x - g x) := by
  simp only [mean,mul_sub,sum_sub_distrib]

theorem mean_const (hD : D.Stochastic) (ι : Initial d b) (c : ℝ) :
    D.mean ι (fun _ => c) = c := by
  rw [mean,← sum_mul,(atom_balanced hD ι).2.1,one_mul]

theorem mean_reward (hD : D.Stochastic) (ι : Initial d b) :
    D.mean ι (D.priorityReward b.alpha) = D.wValue b ι := by
  obtain ⟨w,_,hv,hl⟩ := wip_stationary hD ι
  rw [mean,atom_lift (fun S => (hl S).1),hv]
  refine sum_congr rfl fun x _ => congrArg (w x * ·) ?_
  rw [Grouped.reward_eq,wip_counts]
  exact count_reward_eq D (counts_valid x)

theorem mean_residual (hD : D.Stochastic) (ι : Initial d b) (ν : ℝ) :
    D.mean ι (D.residualAt b.alpha ν) = (D.gh ν).1 + ν*b.alpha - D.wValue b ι := by
  obtain ⟨w,_,_,hv,hl⟩ := wip_residual hD ι ν
  rw [mean,atom_lift hl,hv]
  rfl

theorem Lip.flow {L : ℝ} (h : D.Lip L) (q : ℝ) : LipschitzWith ⟨L,h.1.le⟩ (D.fluid q) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simpa only [dist_eq_norm,sub_self,abs_zero,zero_add] using! h.fluid q q x y

theorem Lip.pay {L : ℝ} (h : D.Lip L) (q : ℝ) : LipschitzWith ⟨L,h.1.le⟩ (D.priorityReward q) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simpa only [Real.dist_eq,dist_eq_norm,Real.norm_eq_abs,sub_self,abs_zero,zero_add] using!
    h.reward q q x y

theorem invariant_error (hD : D.Stochastic) (ι : Initial d b) (q : ℝ)
    {f : V d → ℝ} {K : ℝ≥0} (hf : LipschitzWith K f) {L : ℝ} (hL : D.Lip L) :
    |D.mean ι (fun x => f (D.fluid q x)) - D.mean ι f| ≤
      K * (L*|q-b.alpha| + noise d / √b.N) := by
  obtain ⟨w,hw,_,hl⟩ := wip_stationary hD ι
  let a : Pop d b → Move b := topK Fin.val
  let g := fun y : Pop d b => f (proportions b (counts y))
  simp only [mean,atom_lift (fun S => (hl S).1)]
  change (|_ - ∑ x, w x * g x|) ≤ _
  rw [← hw.2.2 g,← sum_sub_distrib]
  simp only [← mul_sub]
  refine mean_abs_le hw.1 hw.2.1 fun x => ?_
  let p := proportions b (counts x)
  let r := D.fluid q p
  let u := a x
  have hc : center D x u = D.fluid b.alpha p := step_center hD x u (wip_counts x)
  have hlip : ‖r - center D x u‖ ≤ L*|q-b.alpha| := by
    rw [hc]
    simpa [r] using hL.fluid q b.alpha p p
  have hg (y) : |f r - g y| ≤ K * (L*|q-b.alpha| + ‖proportions b (counts y) - center D x u‖) := by
    rw [← Real.dist_eq]
    apply (hf.dist_le_mul ..).trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [dist_eq_norm]
    exact (norm_sub_le_norm_sub_add_norm_sub r (center D x u) (proportions b (counts y))).trans
      (add_le_add hlip (norm_sub_rev ..).le)
  have he : f r - (labelledChain hD a).T g x = ∑ y, D.step x u y * (f r - g y) := by
    simp only [mul_sub,sum_sub_distrib,← sum_mul,step_total hD,one_mul]
    rfl
  change |f r - (labelledChain hD a).T g x| ≤ _
  rw [he]
  apply (mean_abs (step_nonneg hD x u)).trans
  refine (sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hg y) (step_nonneg hD x u y)).trans ?_
  simp only [mul_left_comm (D.step x u _) (K:ℝ),← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simp only [mul_add,sum_add_distrib,← sum_mul,step_total hD,one_mul]
  exact add_le_add_right (norm_noise hD x u) _

end Arm
end Competing
