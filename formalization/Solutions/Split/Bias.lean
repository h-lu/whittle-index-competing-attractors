module
public import Solutions.Split.Local

/-! Subtract the optimal finite-population bias from the empirical
single-arm bias. The resulting inequality applies to every legal move. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset
open scoped Classical
namespace Competing
open Support Comparison
variable {d : ℕ} {D : Arm d} {A : RationalArm d} {b : Budget}

namespace Arm

def priceLoss (D : Arm d) (ν : ℝ) (ι : Initial d b) :=
  (D.gh ν).1 + ν*b.alpha - D.hard b ι

def chargeCost (D : Arm d) (ν : ℝ) (x : Pop d b) (u : Move b) :=
  ∑ i, ∑ a, fraction b (counts x,activeCounts x u) i a * D.slack ν i a

theorem priceLoss_bounds (hD : D.Standard) (ν : ℝ) (ι : Initial d b) :
    0 ≤ D.priceLoss ν ι ∧ D.lossOpt b ι ≤ D.priceLoss ν ι := by
  have hl : D.lossOpt b ι ≤ D.priceLoss ν ι := sub_le_sub_right
    (dual_bound hD.1 hD.2.1 (show b.alpha ∈ Set.Icc (0:ℝ) 1 from
      ⟨b.alpha_pos.le,b.alpha_lt.le⟩) ν) _
  exact ⟨(gap_bounds hD.1 b ι).1.trans hl,hl⟩

theorem chargeCost_priority (D : Arm d) (ν : ℝ) (x : Pop d b) :
    D.chargeCost ν x (topK Fin.val x) = D.residualAt b.alpha ν (Cell.pt (cellOf x)) := by
  change _ = D.residualAt b.alpha ν (proportions b (counts x))
  rw [chargeCost,wip_counts,residualAt,(counts_valid x).fraction_eq]

theorem chargeCost_upper (hD : D.Standard) (ν : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ b : Budget, ∀ (x : Pop d b) u, D.chargeCost ν x u ≤ C := by
  obtain ⟨l,C,_,hp,hh⟩ := slack_range hD.1 hD.2.1 ν
  refine ⟨C,hp,fun b x u => ?_⟩
  have hu (i a) : D.slack ν i a ≤ C := (hh i a).elim (fun h => h.trans_le hp.le) fun h => h.2
  have hf := move_feasible x u
  exact (sum_le_sum (s := univ) fun i _ => sum_le_sum (s := univ) fun a _ =>
    mul_le_mul_of_nonneg_left (hu i a)
      (show 0 ≤ fraction b (counts x,activeCounts x u) i a by unfold fraction; positivity)).trans_eq
    (by simp only [← sum_mul,fraction_total (z := (counts x,activeCounts x u)) hf,one_mul])

def averageBias (D : Arm d) (ν : ℝ) (x : Pop d b) :=
  dot (proportions b (counts x)) (D.gh ν).2

theorem expected_dot (hD : D.Stochastic) (x : Pop d b) (u : Move b) (g : V d) :
    ∑ y, D.step x u y * dot (proportions b (counts y)) g =
    ∑ i, ∑ a, fraction b (counts x,activeCounts x u) i a * dot (D.row i a) g := by
  have he : (∑ y, D.step x u y * dot (proportions b (counts y)) g) =
      dot (Concentration.center D x u) g := by
    simp only [dot,Concentration.center,vsum_apply,PiLp.smul_apply,
      smul_eq_mul,mul_sum,sum_mul,mul_assoc]
    rw [sum_comm]
  rw [he]
  simp only [dot,center_flow hD,sum_mul,row_apply,mul_assoc,mul_sum]
  rw [sum_comm (f := fun j i => ∑ a, fraction b (counts x,activeCounts x u) i a *
    (D.P a i j * g j))]
  exact sum_congr rfl fun _ _ => sum_comm

theorem chargeCost_eq (hD : D.Stochastic) (ν : ℝ) (x : Pop d b) (u : Move b) :
    D.chargeCost ν x u = (D.gh ν).1 + ν*b.alpha - D.reward x u +
      (D.averageBias ν x - ∑ y, D.step x u y * D.averageBias ν y) := by
  let z := (counts x,activeCounts x u)
  have hz : Feasible b z.1 z.2 := move_feasible x u
  have hv : ∑ i, ∑ a, fraction b z i a * bit a = b.alpha := by
    simpa [Fintype.sum_bool,bit] using fraction_active hz
  have ha : ∑ i, ∑ a, fraction b z i a * (ν * bit a) = ν * b.alpha := by
    conv_rhs => rw [← hv]
    simp only [mul_sum,mul_left_comm]
  have hg : ∑ i, ∑ a, fraction b z i a * (D.gh ν).1 = (D.gh ν).1 := by
    simp only [← sum_mul,fraction_total hz,one_mul]
  have hh : ∑ i, ∑ a, fraction b z i a * (D.gh ν).2 i =
      dot (proportions b z.1) (D.gh ν).2 := by simp only [← sum_mul,fraction_mass hz,dot]
  rw [Grouped.reward_eq,← fraction_payoff D b z]
  unfold averageBias
  rw [expected_dot hD]
  unfold z at *
  simp only [chargeCost,slack,charged,mul_sub,mul_add,sum_add_distrib,
    sum_sub_distrib,payoffLP,ha,hg,hh]
  ring

end Arm

theorem RationalArm.good.price_bias (h : A.good) (ν : ℝ) (ι : Initial d b) :
    ∃ v : Pop d b → ℝ, ∀ x u, A.real.priceLoss ν ι + v x ≤
      A.real.chargeCost ν x u + ∑ y, A.real.step x u y * v y := by
  let p : Alg.Population := ⟨⟨_,A,h⟩,b⟩
  obtain ⟨c,g,hc⟩ := (p.valid false).complete
  obtain ⟨_,_,_,hu⟩ := hc.selector
  simp only [Alg.Population.mdp,Alg.cast_payQ,Alg.cast_stepQ,Bool.false_eq_true,↓reduceIte] at hu
  refine ⟨fun x => A.real.averageBias ν x - g x,fun x u => ?_⟩
  rw [Arm.priceLoss,p.hard_value hc ι,Arm.chargeCost_eq h.1]
  simp only [mul_sub,sum_sub_distrib]
  linarith [hu x u trivial]

end Competing
