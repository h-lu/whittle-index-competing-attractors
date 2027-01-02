/-
Adapted from Haibo Lu, Whittle singular equilibrium (2026), Apache-2.0.
See licenses/Whittle-NOTICE.txt, licenses/Whittle-Apache-2.0.txt and reports/reuse.tsv.
Changes for competing attractors: selected excerpts, imports, namespaces and names.
-/
module
public import Solutions.Reuse.FluidMass
public import Solutions.Reuse.Index
public import Solutions.Reuse.LPIdentity

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Competing

open Support
variable {d : ℕ} {D : Arm d} {q ν : ℝ} {p : V d} {i j : State d}

namespace Arm
theorem Fixed.dual (h : D.Fixed q p) (hS : D.Standard) : ∃ ν, dualPrice D q p ν := by
  by_cases hr : Regular q p
  · obtain ⟨i,ha,hb⟩ := ((regular_iff h.simplex h.1 h.2.1).mp hr).exists
    exact ⟨D.index i, Or.inl ⟨i,ha,hb,rfl⟩⟩
  · obtain ⟨j,hj⟩ := not_not.mp hr
    obtain ⟨l,hl⟩ := has_next h.simplex (i := j)
      (lt_of_eq_of_lt hj h.2.1)
    exact ⟨D.index j,Or.inr ⟨j,l,hj,hl,hS.2.2.2 (adjacent hl).le,le_rfl⟩⟩

theorem pos_active (hm : simplex p) (h : 0 < Competing.z q p i true) :
    before p i < q := lt_of_not_ge fun hh => h.ne' (empty_of_le hm hh)

theorem pos_passive (h : 0 < Competing.z q p i false) : q < through p i := by
  refine lt_of_not_ge fun hh => h.ne' ?_
  rw [priority_false,full_of_le hh,sub_self]

theorem Fixed.slack (h : D.Fixed q p) (hS : D.Standard) (hv : dualPrice D q p ν)
    (i : State d) (a : Bool) (ha : 0 < Competing.z q p i a) : D.slack ν i a = 0 := by
  apply hS.slack
  rcases hv with ⟨j,hl,hu,rfl⟩ | ⟨j,l,hj,hl,hv⟩
  · obtain ⟨hb,ht⟩ := (partial_iff h.simplex).mp ⟨hl,hu⟩
    cases a
    · apply (hS.passive _ _).mpr
      apply hS.2.2.2
      exact le_of_not_gt fun hi =>
        (pos_passive ha).not_ge ((h.simplex.through_le hi).trans hb.le)
    · apply hS.active
      apply hS.2.2.2
      exact le_of_not_gt fun hi =>
        (pos_active h.simplex ha).not_ge (ht.le.trans (h.simplex.through_le hi))
  · change through p j = q at hj
    cases a
    · apply (hS.passive _ _).mpr
      have hi : j < i := lt_of_not_ge fun hij =>
        (pos_passive ha).not_ge ((h.simplex.mono_through hij).trans_eq hj)
      exact (hS.2.2.2 (show l ≤ i by rw [Fin.le_def]; rw [Fin.lt_def] at hi; omega)).trans hv.1
    · apply hS.active
      exact hv.2.trans (hS.2.2.2 (le_of_not_gt fun hi =>
        (pos_active h.simplex ha).not_ge (hj.symm.trans_le (h.simplex.through_le hi))))

theorem Fixed.value (h : D.Fixed q p) (hS : D.Standard) (hv : dualPrice D q p ν) :
    D.priorityReward q p = D.relaxed q ∧ D.relaxed q = (D.gh ν).1 + ν * q := by
  rw [← priority_payoff]
  exact dual_optimum hS.1 hS.2.1 h.lp ν
    ((h.lp.zero_slack hS.1 hS.2.1 ν).mpr (h.slack hS hv))

theorem Fixed.reward (h : D.Fixed q p) (hS : D.Standard) :
    D.priorityReward q p = D.relaxed q := by
  obtain ⟨_,hv⟩ := h.dual hS
  exact (h.value hS hv).1

end Arm

end Competing
