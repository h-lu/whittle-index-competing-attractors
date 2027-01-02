module
public import Solutions.Comparison.Rounding
public import Solutions.Reuse.ConditionalConcentration

/-! Conditional mean, concentration and reward estimates for the rounded policy. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Real
namespace Competing.Comparison
open Support Concentration
variable {d : ℕ} {b : Budget} {D : Arm d} {w : Occupation d} {σ : OneRule d}
  {x : Pop d b} {u : Move b}

def Tracks (w : Occupation d) (σ : OneRule d) (x : Pop d b) (u : Move b) :=
  ∀ i a, w i a - fraction b (counts x,activeCounts x u) i a ≤
    missing w x i * (σ i a).toReal + 1 / b.N

theorem tracked_column (ht : Tracks w σ x u) (F : State d → Bool → ℝ)
    (L : ℝ) (hF : ∀ i a, F i a ∈ Set.Icc 0 L) :
    (∑ i, ∑ a, w i a * F i a) - (∑ i, ∑ a, fraction b (counts x,activeCounts x u) i a * F i a)
      ≤ (∑ i, missing w x i * (∑ a, (σ i a).toReal * F i a)) + 2 * d * L / b.N := by
  have he : (2 : ℝ) * d * L / b.N = ∑ _i : State d, ∑ _a : Bool, 1 / b.N * L := by
    simp [State]; ring
  rw [he,← sum_add_distrib,← sum_sub_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_le_sum fun a _ => ?_
  rw [← sub_mul,← mul_assoc]
  exact (mul_le_mul_of_nonneg_right (ht i a) (hF i a).1).trans
    (by
      rw [add_mul]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (hF i a).2 (by positivity)))

theorem center_flow (hD : D.Stochastic) (x : Pop d b) (u : Move b) (j : State d) :
    center D x u j = ∑ i, ∑ a, fraction b (counts x,activeCounts x u) i a * D.P a i j := by
  unfold center
  rw [D.step_draw_test x u (proportions b)]
  exact draw_coord hD (move_feasible x u) _

theorem flow_deficit (hD : D.Stochastic) (hw : D.feasibleLP b.alpha w)
    (ht : Tracks w σ x u) (j : State d) :
    (∑ a, w j a) - center D x u j ≤
      (∑ i, missing w x i * (Arm.mixed hD σ).P i j) + 2 * d / b.N := by
  rw [hw.2.1 j, center_flow hD]
  exact (tracked_column ht (fun i a => D.P a i j) 1
    (fun i a => ⟨hD.nonneg ..,(hD.2 i a).coord_le j⟩)).trans_eq (by rw [mul_one]; rfl)

theorem reward_deficit (hw : D.feasibleLP b.alpha w) (ht : Tracks w σ x u)
    {M : ℝ} (hr : ∀ i a, |D.r a i| ≤ M) :
    D.payoffLP w - D.reward x u ≤ (∑ i, missing w x i) * (2*M) + 2 * d * (2*M) / b.N := by
  let F := fun i a => D.r a i + M
  have hF (i a) : F i a ∈ Set.Icc 0 (2*M) := by
    obtain ⟨h1,h2⟩ := abs_le.mp (hr i a)
    unfold F
    exact ⟨by linarith,by linarith⟩
  have h (i) : ∑ a, (σ i a).toReal * F i a ≤ 2*M := by
    refine (sum_le_sum (s := univ) fun a _ => mul_le_mul_of_nonneg_left
      (hF i a).2 (ENNReal.toReal_nonneg (a := σ i a))).trans_eq ?_
    rw [← sum_mul,pmf_total,one_mul]
  have he (z : Occupation d) (hz : ∑ i, ∑ a, z i a = 1) :
      ∑ i, ∑ a, z i a * F i a = D.payoffLP z + M := by
    simp only [F,mul_add,sum_add_distrib,← sum_mul,hz,one_mul,Arm.payoffLP]
  have ht' := tracked_column ht F _ hF
  rw [he _ hw.2.2.1,he _ (fraction_total (z := (counts x,activeCounts x u))
    (move_feasible x u)),fraction_payoff,← Grouped.reward_eq,add_sub_add_right_eq_sub] at ht'
  rw [sum_mul]
  exact ht'.trans (add_le_add (sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (h i) (missing_nonneg ..)) le_rfl)

def shock (D : Arm d) (x : Pop d b) (u : Move b) (y : Pop d b) (j : State d) :=
  2 * (d : ℝ) / b.N + |(proportions b (counts y) - center D x u) j|

theorem shock_nonneg (D : Arm d) (x : Pop d b) (u : Move b) (y : Pop d b) (j : State d) :
    0 ≤ shock D x u y j := by unfold shock; positivity

theorem advance (hD : D.Stochastic) (hw : D.feasibleLP b.alpha w) (ht : Tracks w σ x u)
    (y : Pop d b) (j : State d) :
    missing w y j ≤ (∑ i, missing w x i * (Arm.mixed hD σ).P i j) + shock D x u y j := by
  rw [missing, sub_le_comm,le_min_iff]
  refine ⟨sub_le_self _ (add_nonneg (sum_nonneg fun i _ => mul_nonneg (missing_nonneg ..)
    ((Arm.mixed hD σ).nonneg ..)) (shock_nonneg ..)), ?_⟩
  unfold shock
  rw [PiLp.sub_apply]
  have h := flow_deficit hD hw ht j
  linarith [neg_le_abs (proportions b (counts y) j - center D x u j)]

theorem coord_noise (hD : D.Stochastic) (x : Pop d b) (u : Move b) (j : State d) :
    ∑ y, D.step x u y * |(proportions b (counts y) - center D x u) j| ≤
      2 * exp (1/2) / √b.N := by
  have h (r : ℝ) : |r| * √b.N ≤ exp (1 * (√b.N * r)) + exp (-1 * (√b.N * r)) := by
    rw [mul_comm,← abs_of_nonneg b.sqrt_pos.le,← abs_mul,abs_of_nonneg b.sqrt_pos.le,
      one_mul,neg_one_mul]
    rw [abs_le]
    constructor <;> linarith [add_one_le_exp (√b.N * r),add_one_le_exp (-(√b.N * r)),
      exp_pos (√b.N * r), exp_pos (-(√b.N * r))]
  rw [le_div_iff₀ b.sqrt_pos,sum_mul]
  simp only [mul_assoc]
  refine (sum_le_sum fun y _ => mul_le_mul_of_nonneg_left
    (h _) (Arm.step_nonneg hD x u y)).trans ?_
  simp only [mul_add, sum_add_distrib]
  simpa only [neg_sq,one_pow, two_mul] using
    add_le_add (coord_mgf hD x u j 1) (coord_mgf hD x u j (-1))

theorem sqrt_le_N (b : Budget) : √b.N ≤ b.N := by
  have h : (1 : ℝ) ≤ b.N := by exact_mod_cast b.N_pos
  exact sqrt_le_iff.mpr ⟨b.N_real.le,by nlinarith⟩

def noise (d : ℕ) : ℝ := d * (2 * d + 2 * exp (1/2))

theorem shock_bound (hD : D.Stochastic) (x : Pop d b) (u : Move b) :
    ∑ y, D.step x u y * ∑ j, shock D x u y j ≤ noise d / √b.N := by
  simp only [mul_sum]
  rw [sum_comm]
  have h (j : State d) : ∑ y, D.step x u y * shock D x u y j ≤
      (2 * d + 2 * exp (1/2)) / √b.N := by
    simp only [shock,mul_add,sum_add_distrib,← sum_mul, Arm.step_total hD,one_mul]
    rw [add_div]
    exact add_le_add (div_le_div_of_nonneg_left (by positivity) b.sqrt_pos
      (sqrt_le_N b)) (coord_noise hD x u j)
  exact (sum_le_sum fun j _ => h j).trans_eq (by simp [noise,State,mul_div_assoc])

end Competing.Comparison
