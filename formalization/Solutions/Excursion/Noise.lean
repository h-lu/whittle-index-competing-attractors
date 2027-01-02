module
public import Solutions.Excursion.Confinement
public import Solutions.Recovery.Stationary

/-! A single innovation bound applies to every feasible count allocation.
It is obtained from the actual product step at a labelled lift. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter Finset Topology Real
open scoped Classical
namespace Competing
open Support Concentration
variable {d : ℕ} {D : Arm d} {b : Budget} {S : Set ℝ} {e c : ℝ}

theorem budgets.absorb (S : Set ℝ) (he : 0 < e) (k : ℝ) :
    ∀ᶠ b in budgets S, k * b.decay e ≤ b.decay (e/2) := by
  filter_upwards [(exponential S (half_pos he)).eventually (eventually_ge_atTop k)] with b hb
  rw [← b.decay_neg] at hb
  exact (mul_le_mul_of_nonneg_right hb (b.decay_pos _).le).trans_eq
    (by rw [← b.decay_add];congr 1;ring)

theorem budgets.grid (S : Set ℝ) (d : ℕ) (he : 0 < e) :
    ∀ᶠ b in budgets S, d / (b.N:ℝ) < e :=
  ((N S).const_div_atTop (d:ℝ)).eventually (gt_mem_nhds he)

theorem Budget.decay_le_one (b : Budget) (he : 0 ≤ e) : b.decay e ≤ 1 :=
  (b.decay_anti.antitone he).trans_eq b.decay_zero

namespace Arm

def rowMean (D : Arm d) (b : Budget) (m l : Counts d) :=
  ∑ z : Draws m l, D.drawWeight z • proportions b (destinations z)

theorem rowMean_eq (D : Arm d) (x : Pop d b) (a : Move b) :
    D.rowMean b (counts x) (activeCounts x a) = center D x a :=
  (D.step_draw_test x a (proportions b)).symm

theorem rowMean_rank (hD : D.Stochastic) (x : Cell d b) {r : State d → ℕ}
    (hr : Function.Injective r) :
    D.rowMean b x.val (byRank b r x.val) = D.rankedMean r b.alpha (Cell.pt x) := by
  have hf := x.valid.byRank_feasible hr
  ext j
  unfold rowMean rankedMean
  rw [draw_coord hD hf,vsum_apply]
  refine sum_congr rfl fun i _ => ?_
  simp only [Cell.pt,ranked_counts]
  simp only [Fintype.sum_bool,PiLp.add_apply,PiLp.smul_apply,
    smul_eq_mul,proportions,vec_apply,fraction,groupSize,Bool.false_eq_true,↓reduceIte,
    Nat.cast_sub (hf.2.1 i),sub_div,row]
  ring

theorem step_tail (hD : D.Stochastic) (he : 0 < e)
    (x : Pop d b) (a : Move b) :
    ∑ y, D.step x a y * FinChain.miss
      (fun y => tv (proportions b (counts y)) (center D x a) < e) y ≤
        bound d * b.decay (Concentration.rate d * (e/(d:ℝ))^2) := by
  have hd : (0:ℝ) < d := Nat.cast_pos.mpr hD.1
  let c := Concentration.rate d * (e/(d:ℝ))^2
  have hg := mul_le_mul_of_nonneg_right (step_bound hD x a) (b.decay_pos c).le
  rw [sum_mul] at hg
  refine le_trans ?_ hg
  refine sum_le_sum fun y _ => ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (step_nonneg hD ..)
  rw [FinChain.miss]
  split
  · exact mul_nonneg (exp_pos _).le (b.decay_pos _).le
  next hh =>
    have ht := (div_le_iff₀' hd).mpr (show e ≤
        d*‖proportions b (counts y) - center D x a‖ by
      linarith [not_lt.mp hh,tv_le_norm (proportions b (counts y)) (center D x a)])
    rw [Budget.decay,← exp_add,one_le_exp_iff]
    unfold c
    linarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ht 2)
      (mul_nonneg (rate_pos hD.1).le b.N_real.le)]

def kernel (hD : D.Stochastic) (a : Cell d b → Counts d)
    (ha : ∀ x, Feasible b x.val (a x)) : FinChain (Cell d b) where
  P x y := D.countStep x.val (a x) y.val
  nonneg _ _ := count_nonneg hD ..
  total x := by
    rw [sum_coe_sort _ (D.countStep x.val (a x))]
    exact count_sum hD (ha x)

theorem kernel_apply (hD : D.Stochastic) (a : Cell d b → Counts d)
    (ha : ∀ x, Feasible b x.val (a x)) (g : Counts d → ℝ) (x) :
    (kernel hD a ha).T (Bias.grid b g) x = D.pushBias g x.val (a x) := by
  rw [pushBias,← count_test D (ha x) g,← sum_coe_sort]
  rfl

theorem kernel_noise (hD : D.Stochastic) (S : Set ℝ) (he : 0 < e) :
    ∃ c, 0 < c ∧ ∀ᶠ b in budgets S, ∀ a : Cell d b → Counts d,
      ∀ ha : ∀ x, Feasible b x.val (a x), ∀ x, (kernel hD a ha).inside 1 x
        (fun y => tv (Cell.pt y) (D.rowMean b x.val (a x)) < e) (b.decay c) := by
  have hd := hD.1
  have h := mul_pos (rate_pos hd) (pow_pos (div_pos he (Nat.cast_pos.mpr hd)) 2)
  refine ⟨_,half_pos h,?_⟩
  filter_upwards [budgets.absorb S h (bound d)] with b hb
  intro a ha x
  let g := FinChain.miss (fun y => tv (proportions b y) (D.rowMean b x.val (a x)) < e)
  unfold FinChain.inside
  rw [pow_one]
  change (kernel hD a ha).T (Bias.grid b g) x ≤ _
  rw [kernel_apply]
  obtain ⟨y,u,hy,hu⟩ := (ha x).joint_lift
  unfold g
  rw [← hy,← hu,rowMean_eq,pushBias_step]
  exact (step_tail hD he y u).trans hb

end Arm
end Competing
