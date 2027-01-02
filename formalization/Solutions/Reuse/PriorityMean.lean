/-
Adapted from Haibo Lu, Whittle singular equilibrium (2026), Apache-2.0.
See licenses/Whittle-NOTICE.txt, licenses/Whittle-Apache-2.0.txt and reports/reuse.tsv.
Changes for competing attractors: selected excerpts, imports, namespaces and names.
-/
module
public import Solutions.Reuse.FluidLip
public import Solutions.Reuse.ExpectedCounts

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Competing

open Finset Support
variable {d : ℕ} {D : Arm d} {b : Budget} {m l : Counts d}

theorem cast_sub_posPart (n k : ℕ) : ((n-k : ℕ) : ℝ) = max ((n:ℝ) - k) 0 := by
  rcases le_total k n with h|h
  · rw [Nat.cast_sub h,max_eq_left (sub_nonneg.mpr (by exact_mod_cast h))]
  · rw [Nat.sub_eq_zero_of_le h,Nat.cast_zero,max_eq_right (sub_nonpos.mpr (by exact_mod_cast h))]

theorem allocation_counts (b : Budget) (m : Counts d) (i : State d) :
    Arm.allocation b.alpha (proportions b m) i = (wCounts b m i : ℝ) / b.N := by
  have hs : (univ.filter (fun k : State d => k.val < i.val)) = Iio i := by
    ext; simp
  simp only [Arm.allocation,proportions,vec_apply,Budget.alpha,wCounts,byRank,hs,
    Nat.cast_min,cast_sub_posPart,Nat.cast_sum,← sum_div,← sub_div]
  rw [← min_div_div_right b.N_real.le,← max_div_div_right b.N_real.le,zero_div]

theorem ValidCounts.fraction_eq (h : ValidCounts b m) :
    Competing.z b.alpha (proportions b m) = fraction b (m,wCounts b m) := by
  funext i a
  cases a
  · rw [priority_false,allocation_counts]
    simp [fraction,groupSize, Nat.cast_sub (h.wip_feasible.2.1 i),
      proportions,sub_div]
  · exact allocation_counts b m i

theorem count_reward_eq (D : Arm d) (h : ValidCounts b m) :
    D.priorityReward b.alpha (proportions b m) = countReward D b m (wCounts b m) := by
  rw [← priority_payoff,h.fraction_eq,fraction_payoff]

theorem draw_coord (hD : D.Stochastic) (h : Feasible b m l) (j : State d) :
    (∑ y : Draws m l, D.drawWeight y • proportions b (destinations y)) j =
      ∑ i, ∑ a, fraction b (m,l) i a * D.P a i j := by
  rw [← fraction_successor hD (z := (m,l)) h j,countNext,D.count_test h]
  simp only [vsum_apply,PiLp.smul_apply,smul_eq_mul]

theorem ValidCounts.fluid (h : ValidCounts b m) (hD : D.Stochastic) :
    D.fluid b.alpha (proportions b m) =
      ∑ y : Draws m (wCounts b m), D.drawWeight y • proportions b (destinations y) := by
  ext j
  rw [Arm.fluid_apply,draw_coord hD h.wip_feasible,h.fraction_eq]

theorem step_center (hD : D.Stochastic) (x : Pop d b) (a : Move b)
    (ha : activeCounts x a = wCounts b (counts x)) :
    ∑ y, D.step x a y • proportions b (counts y) =
      D.fluid b.alpha (proportions b (counts x)) := by
  rw [D.step_draw_test x a (proportions b),ha,(counts_valid x).fluid hD]

end Competing
