module
public import Solutions.Optimizer.Mixture

/-! At a quota bracketed by optimal selectors the mixing coefficient is forced. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset
open scoped Classical
namespace Competing
open Support
variable {d : ℕ} {D : Arm d} {A : RationalArm d} {q ν : ℝ}
  {w : Occupation d} {f g : Rule d} {x : V d}

def leftWeight (a b q : ℝ) := (b-q)/(b-a)
def rightWeight (a b q : ℝ) := (q-a)/(b-a)

def Arm.interpolate (D : Arm d) (f g : Rule d) (q : ℝ) : Occupation d :=
  leftWeight (D.usage f) (D.usage g) q • D.ruleOcc f +
  rightWeight (D.usage f) (D.usage g) q • D.ruleOcc g

theorem Arm.interval_optimum (hD : D.Stochastic) (hR : D.Recurrent)
    (hf : D.optimalRule ν f) (hg : D.optimalRule ν g) (hlt : D.usage f < D.usage g)
    (hq : q ∈ Set.Icc (D.usage f) (D.usage g)) :
    optimum D q (D.interpolate f g q) ∧ D.relaxed q = (D.gh ν).1 + ν * q := by
  let s := leftWeight (D.usage f) (D.usage g) q
  let t := rightWeight (D.usage f) (D.usage g) q
  have hpos := sub_pos.mpr hlt
  have hs : 0 ≤ s := div_nonneg (sub_nonneg.mpr hq.2) hpos.le
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hq.1) hpos.le
  have hst : s+t = 1 := by unfold s t leftWeight rightWeight; field_simp; ring
  have he : s*D.usage f+t*D.usage g = q := by
    unfold s t leftWeight rightWeight; field_simp; ring
  have hv := (rule_feasible hD hR f).combo (rule_feasible hD hR g) hs ht hst
  rw [he] at hv
  have hval := dual_optimum hD hR hv ν (by
    rw [payoff_combo,hf.payoff hD hR,hg.payoff hD hR]
    linear_combination (D.gh ν).1 * hst + ν * he)
  exact ⟨⟨hv,hval.1⟩,hval.2⟩

theorem optimum.tight (hw : optimum D q w) (hS : D.Standard)
    (hν : D.relaxed q = (D.gh ν).1 + ν*q) : D.Tight ν w :=
  (hw.1.zero_slack hS.1 hS.2.1 ν).mp (hw.2.trans hν)

namespace RationalArm.good

theorem interval_unique (h : A.good) (hf : A.real.optimalRule ν f)
    (hg : A.real.optimalRule ν g) (hlt : A.real.usage f < A.real.usage g)
    (hq : q ∈ Set.Icc (A.real.usage f) (A.real.usage g)) (hw : optimum A.real q w) :
    w = A.real.interpolate f g q := by
  have hν := (Arm.interval_optimum h.1 h.standard.2.1 hf hg hlt hq).2
  have hne : f ≠ g := fun e => hlt.ne (congrArg _ e)
  obtain ⟨s,t,_,_,hst,he⟩ := h.mixture hf hg hne hw.1 (hw.tight h.standard hν)
  have hq' := hw.1.2.2.2
  rw [he] at hq'
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,sum_add_distrib,← mul_sum] at hq'
  change s * A.real.usage f + t * A.real.usage g = q at hq'
  have hpos := (sub_pos.mpr hlt).ne'
  have hs : s = leftWeight (A.real.usage f) (A.real.usage g) q := by
    rw [leftWeight,eq_div_iff hpos]
    linear_combination A.real.usage g * hst - hq'
  have ht : t = rightWeight (A.real.usage f) (A.real.usage g) q := by
    rw [rightWeight,eq_div_iff hpos]
    linear_combination hq' - A.real.usage f * hst
  rw [he,hs,ht]
  rfl

theorem price (h : A.good) (hq : q ∈ Set.Ioo (0:ℝ) 1) :
    ∃ ν, A.real.relaxed q = (A.real.gh ν).1 + ν * q := by
  obtain ⟨ν,f,g,hf,hg,hl,hu⟩ := Arm.bracket h.1 h.standard.2.1 hq.1 hq.2.le
  exact ⟨ν,(Arm.interval_optimum h.1 h.standard.2.1 hf hg (hl.trans_le hu) ⟨hl.le,hu⟩).2⟩

theorem optimizer_unique (h : A.good) (hq : q ∈ Set.Ioo (0:ℝ) 1)
    (hw : optimum A.real q w) {v} (hv : optimum A.real q v) : w = v := by
  obtain ⟨_,_,_,hf,hg,hl,hu⟩ := Arm.bracket h.1 h.standard.2.1 hq.1 hq.2.le
  exact (h.interval_unique hf hg (hl.trans_le hu) ⟨hl.le,hu⟩ hw).trans
    (h.interval_unique hf hg (hl.trans_le hu) ⟨hl.le,hu⟩ hv).symm

end RationalArm.good

def Arm.optimizer (D : Arm d) (q : ℝ) := Classical.epsilon (optimum D q)
def Arm.equilibrium (D : Arm d) (q : ℝ) := marg (D.optimizer q)

theorem Arm.Standard.optimizer_spec (h : D.Standard) (hq : q ∈ Set.Icc (0:ℝ) 1) :
    optimum D q (D.optimizer q) := Classical.epsilon_spec (lp_attained h.1 h.2.1 hq)

theorem Arm.Fixed.optimum (hx : D.Fixed q x) (hS : D.Standard) :
    Competing.optimum D q (z q x) := ⟨hx.lp,(priority_payoff ..).trans (hx.reward hS)⟩

namespace RationalArm.good

theorem opt (h : A.good) (hq : q ∈ Set.Ioo (0:ℝ) 1) :
    optimum A.real q (A.real.optimizer q) :=
  h.standard.optimizer_spec (Set.Ioo_subset_Icc_self hq)

theorem equilibrium_spec (h : A.good) (hq : q ∈ Set.Ioo (0:ℝ) 1) :
    A.real.Fixed q (A.real.equilibrium q) := by
  obtain ⟨_,hν⟩ := h.price hq
  exact h.fixed_of_tight hq (h.opt hq).1 ((h.opt hq).tight h.standard hν)

theorem equilibrium_z (h : A.good) (hq : q ∈ Set.Ioo (0:ℝ) 1) :
    z q (A.real.equilibrium q) = A.real.optimizer q :=
  h.optimizer_unique hq ((h.equilibrium_spec hq).optimum h.standard) (h.opt hq)

theorem fixed_iff (h : A.good) (hq : q ∈ Set.Ioo (0:ℝ) 1) (x) :
    A.real.Fixed q x ↔ x = A.real.equilibrium q := by
  refine ⟨fun hx => ?_,fun he => he.symm ▸ h.equilibrium_spec hq⟩
  exact (marg_priority q x).symm.trans
    (congrArg marg (h.optimizer_unique hq (hx.optimum h.standard) (h.opt hq)))

theorem optimum_iff (h : A.good) (hq : q ∈ Set.Ioo (0:ℝ) 1) (w) :
    optimum A.real q w ↔ w = z q (A.real.equilibrium q) := by
  rw [h.equilibrium_z hq]
  exact ⟨fun hw => h.optimizer_unique hq hw (h.opt hq),fun hw => hw.symm ▸ h.opt hq⟩

end RationalArm.good
end Competing
