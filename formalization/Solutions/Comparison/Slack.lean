module
public import Solutions.Comparison.Uniform

/-! Charge at the limiting quota and a start-specific identity at the actual quota. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Filter Topology
open scoped Classical
namespace Competing
open Support Comparison
variable {d : ℕ} {D : Arm d} {b : Budget}

theorem Arm.feasibleLP.quota {q : ℝ} {v : Occupation d} (h : D.feasibleLP q v) :
    q ∈ Set.Icc (0:ℝ) 1 := by
  rw [← h.2.2.2]
  refine ⟨sum_nonneg fun _ _ => h.1 .., ?_⟩
  exact (sum_le_sum fun i _ => single_le_sum (f := v i) (fun _ _ => h.1 ..)
    (mem_univ true)).trans_eq h.2.2.1

theorem Arm.supporting.eq {q ν : ℝ} (h : D.supporting q ν)
    (hD : D.Stochastic) (hR : D.Recurrent) (hq : q ∈ Set.Icc (0:ℝ) 1) :
    D.relaxed q = (D.gh ν).1 + ν * q := by
  obtain ⟨f,hf⟩ := Arm.optimal_exists hD hR ν
  have hw := Arm.rule_feasible hD hR f
  have ht := (Arm.payoff_le_relaxed hw).trans (h _ hw.quota)
  rw [hf.payoff hD hR] at ht
  exact le_antisymm (Arm.dual_bound hD hR hq ν) (by linarith)

namespace Arm
def observed (a : Pop d b → Move b) (p : Pop d b → ℝ) : Occupation d :=
  fun i c => ∑ x, p x * fraction b (counts x,activeCounts x (a x)) i c

theorem observed_test (a : Pop d b → Move b) (p : Pop d b → ℝ) (f : Occupation d) :
    ∑ i, ∑ c, observed a p i c * f i c =
    ∑ x, p x * ∑ i, ∑ c, fraction b (counts x,activeCounts x (a x)) i c * f i c := by
  simp only [observed,mul_sum,sum_mul,mul_assoc]
  rw [sum_comm (s := (univ : Finset (Pop d b)))]
  exact sum_congr rfl fun i _ => sum_comm

theorem observed_feasible {hD : D.Stochastic} {a : Pop d b → Move b} {p : Pop d b → ℝ}
    (hp : (labelledChain hD a).Balanced p) : D.feasibleLP b.alpha (observed a p) := by
  have hm (i) : ∑ c, observed a p i c = ∑ x, p x * proportions b (counts x) i := by
    unfold observed
    rw [sum_comm]
    exact sum_congr rfl fun x _ => by
      rw [← mul_sum,fraction_mass (z := (counts x,activeCounts x (a x))) (move_feasible x (a x))]
  refine ⟨fun i c => sum_nonneg fun x _ => mul_nonneg (hp.1 x)
    (by unfold fraction; positivity),fun i => ?_,?_,?_⟩
  · rw [hm,← hp.2.2 (fun x => proportions b (counts x) i),
      observed_test a p (fun j c => D.P c j i)]
    refine sum_congr rfl fun x _ => congrArg (p x * ·) ?_
    rw [← center_flow hD]
    simp only [FinChain.apply,labelledChain,Concentration.center,vsum_apply,
      PiLp.smul_apply,smul_eq_mul]
  · simp_rw [hm]
    rw [sum_comm]
    refine Eq.trans ?_ hp.2.1
    exact sum_congr rfl fun x _ => by
      rw [← mul_sum,show ∑ i, proportions b (counts x) i = 1 from
        (counts_valid x).simplex.2,mul_one]
  · unfold observed
    rw [sum_comm]
    simp_rw [← mul_sum, fraction_active (z := (counts _,activeCounts _ _)) (move_feasible _ _)]
    rw [← sum_mul,hp.2.1,one_mul]

theorem observed_reward (D : Arm d) (a : Pop d b → Move b) (p : Pop d b → ℝ) :
    D.payoffLP (observed a p) = ∑ x, p x * D.reward x (a x) := by
  unfold payoffLP
  rw [observed_test a p (fun i c => D.r c i)]
  exact sum_congr rfl fun x _ => congrArg (p x * ·)
    ((fraction_payoff D b (counts x,activeCounts x (a x))).trans (Grouped.reward_eq D x _).symm)

def slackMass (D : Arm d) (b : Budget) (ν : ℝ) (m : Counts d) :=
  ∑ i, ∑ c, Competing.z b.alpha (proportions b m) i c * D.slack ν i c

theorem wip_residual (hD : D.Stochastic) (ι : Initial d b) (ν : ℝ) :
    ∃ p : Pop d b → ℝ, (∀ x, 0 ≤ p x) ∧ ∑ x, p x = 1 ∧
      (D.gh ν).1 + ν * b.alpha - D.wValue b ι =
        ∑ x, p x * D.slackMass b ν (counts x) ∧
      ∀ S : Counts d → Prop, D.μ b ι S = ∑ x, p x * (if S (counts x) then 1 else 0) := by
  obtain ⟨p,hp,hv,hμ⟩ := wip_stationary hD ι
  refine ⟨p,hp.1,hp.2.1,?_,fun S => (hμ S).1⟩
  rw [hv,← observed_reward,← (observed_feasible hp).residual,observed_test]
  refine sum_congr rfl fun x _ => ?_
  rw [slackMass,(counts_valid x).fraction_eq, wip_counts]

end Arm
end Competing

namespace Competing.Arm
open Support
variable {d : ℕ} {D : Arm d} {b : Budget}

theorem slack_range (hD : D.Stochastic) (hR : D.Recurrent) (ν : ℝ) :
    ∃ l u : ℝ, 0 < l ∧ 0 < u ∧ ∀ i a,
      D.slack ν i a = 0 ∨ D.slack ν i a ∈ Set.Icc l u := by
  have : Nonempty (State d) := ⟨⟨0,hD.1⟩⟩
  let s : State d × Bool → ℝ := fun p =>
    if 0 < D.slack ν p.1 p.2 then D.slack ν p.1 p.2 else 1
  have hs (p) : 0 < s p := by unfold s; split <;> positivity
  obtain ⟨x,_,hx⟩ := exists_min_image univ s univ_nonempty
  obtain ⟨y,_,hy⟩ := exists_max_image univ s univ_nonempty
  refine ⟨s x,s y,hs _,hs _,fun i a => ?_⟩
  rcases (slack_nonneg hD hR ν i a).eq_or_lt with h|h
  · exact .inl h.symm
  · right
    have e : s (i,a) = D.slack ν i a := ite_eq_left h
    exact ⟨(hx _ (mem_univ _)).trans_eq e,e.symm.trans_le (hy _ (mem_univ _))⟩

theorem slack_bounds {l u ν : ℝ} (hl : 0 < l)
    (hs : ∀ i a, D.slack ν i a = 0 ∨ D.slack ν i a ∈ Set.Icc l u)
    {m : Counts d} (hm : ValidCounts b m) :
    D.badMass b ν m ∈ Set.Icc (0:ℝ) 1 ∧
    l * D.badMass b ν m ≤ D.slackMass b ν m ∧
    D.slackMass b ν m ≤ u * D.badMass b ν m := by
  let F := fraction b (m,wCounts b m)
  have h0 (i a) : 0 ≤ F i a := by unfold F fraction; positivity
  let B := fun i a => if 0 < D.slack ν i a then F i a else 0
  have hb (i a) : 0 ≤ B i a ∧ B i a ≤ F i a := by
    unfold B
    split <;> simp [h0]
  have he (i a) : l * B i a ≤ F i a * D.slack ν i a ∧ F i a * D.slack ν i a ≤ u * B i a := by
    unfold B
    rcases hs i a with h|h
    · simp [h]
    · rw [ite_eq_left (hl.trans_le h.1),mul_comm (F i a)]
      exact ⟨mul_le_mul_of_nonneg_right h.1 (h0 ..),mul_le_mul_of_nonneg_right h.2 (h0 ..)⟩
  unfold badMass slackMass
  rw [hm.fraction_eq]
  simp only [mul_sum]
  exact ⟨⟨sum_nonneg fun i _ => sum_nonneg fun a _ => (hb i a).1,
      (sum_le_sum fun i _ => sum_le_sum fun a _ => (hb i a).2).trans_eq
        (fraction_total (z := (m,wCounts b m)) hm.wip_feasible)⟩,
    sum_le_sum fun i _ => sum_le_sum fun a _ => (he i a).1,
    sum_le_sum fun i _ => sum_le_sum fun a _ => (he i a).2⟩

theorem slack_tail {l u ν : ℝ} (hD : D.Stochastic) (hl : 0 < l) (hu : 0 < u)
    (hs : ∀ i a, D.slack ν i a = 0 ∨ D.slack ν i a ∈ Set.Icc l u)
    (ι : Initial d b) {ε : ℝ} (hε : 0 < ε) :
    let t := D.μ b ι (fun m => ε < D.badMass b ν m)
    let r := (D.gh ν).1 + ν * b.alpha - D.wValue b ι
    0 ≤ t ∧ l * ε * t ≤ r ∧ r ≤ u * (ε + t) := by
  obtain ⟨p,hp,ht,hr,hμ⟩ := wip_residual hD ι ν
  let f := fun x : Pop d b => if ε < D.badMass b ν (counts x) then (1:ℝ) else 0
  have hf (x) : 0 ≤ f x := by unfold f; split <;> norm_num
  have hm (x : Pop d b) : l * ε * f x ≤ D.slackMass b ν (counts x) ∧
      D.slackMass b ν (counts x) ≤ u * (ε + f x) := by
    obtain ⟨⟨h0,h1⟩,h2,h3⟩ := slack_bounds hl hs (counts_valid x)
    unfold f
    refine ⟨le_trans ?_ h2,h3.trans (mul_le_mul_of_nonneg_left ?_ hu.le)⟩
    · split
      · rw [mul_one]; gcongr
      · rw [mul_zero]; exact mul_nonneg hl.le h0
    · split <;> linarith
  dsimp only
  rw [hr, hμ]
  refine ⟨sum_nonneg fun x _ => mul_nonneg (hp x) (hf x), ?_, ?_⟩
  · rw [mul_sum]
    exact sum_le_sum fun x _ => by
      rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left (hm x).1 (hp x)
  · refine (sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hm x).2 (hp x)).trans_eq ?_
    simp_rw [mul_left_comm (p _) u]
    rw [← mul_sum]
    simp only [mul_add,sum_add_distrib,← sum_mul,ht,one_mul,f]

end Competing.Arm
