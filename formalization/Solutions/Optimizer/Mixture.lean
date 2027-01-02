module
public import Solutions.Optimizer.Zero

/-! On a supporting face with two extreme rules, a mixture can be
chosen to reproduce the conditional rule at the unique tie. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset
open scoped Classical
namespace Competing
open Support
variable {d : ℕ} {D : Arm d} {A : RationalArm d} {q ν : ℝ}
  {w : Occupation d} {f g : Rule d} {σ : OneRule d}

theorem bool_sum {a c : Bool} (h : a ≠ c) (r : Bool → ℝ) :
    ∑ b, r b = r a + r c := by
  cases a <;> cases c <;> simp_all [add_comm]

namespace RationalArm.good

theorem conditional_off_tie (h : A.good) (hw : A.real.feasibleLP q w)
    (ht : A.real.Tight ν w) (hσ : Implements w σ)
    (hf : A.real.optimalRule ν f) {i : State d} (hi : A.real.index i ≠ ν) (a : Bool) :
    (σ i a).toReal = if a = f i then 1 else 0 := by
  have non (c : Bool) (hc : c ≠ f i) : (σ i c).toReal = 0 := by
    refine le_antisymm (le_of_not_gt fun hp => hi ?_) ENNReal.toReal_nonneg
    have hpos := Arm.feasible_pos h.1 h.standard.2.1 hw i
    exact h.tie ((Arm.slack_iff h.1 h.standard.2.1 ν i c).mp
      (ht i c ((mul_pos hpos hp).trans_eq (hσ i c).symm))) (hf.action i) hc
  split
  · rename_i ha
    subst a
    have hn : (!f i) ≠ f i := by cases f i <;> decide
    have h' := pmf_total (σ i)
    rw [bool_sum hn,non _ hn,zero_add] at h'
    exact h'
  · exact non a (by assumption)

theorem mixture (h : A.good) (hf : A.real.optimalRule ν f) (hg : A.real.optimalRule ν g)
    (hne : f ≠ g) (hw : A.real.feasibleLP q w) (ht : A.real.Tight ν w) :
    ∃ s t : ℝ, 0 ≤ s ∧ 0 ≤ t ∧ s + t = 1 ∧
      w = s • A.real.ruleOcc f + t • A.real.ruleOcc g := by
  let D := A.real
  have hR := h.standard.2.1
  obtain ⟨k,hk⟩ := Function.ne_iff.mp hne
  have hν := h.tie (hf.action k) (hg.action k) hk
  obtain ⟨σ,hσ⟩ := Arm.feasible_implements hw
  have hp (r : Rule d) : 0 < D.station r k :=
    (hR.positive h.1 r).pos (Arm.station_balanced h.1 hR r) k
  let a := (σ k (f k)).toReal
  let c := (σ k (g k)).toReal
  have hac : a + c = 1 := (bool_sum hk _).symm.trans (pmf_total (σ k))
  have ha : 0 ≤ a := ENNReal.toReal_nonneg
  have hc : 0 ≤ c := ENNReal.toReal_nonneg
  let S := a / D.station f k
  let T := c / D.station g k
  have hS : 0 ≤ S := div_nonneg ha (hp _).le
  have hT : 0 ≤ T := div_nonneg hc (hp _).le
  have hst : 0 < S+T := by
    rcases ha.eq_or_lt with h0|h0
    · exact add_pos_of_nonneg_of_pos hS (div_pos (by linarith) (hp _))
    · exact add_pos_of_pos_of_nonneg (div_pos h0 (hp _)) hT
  let s := S / (S+T)
  let t := T / (S+T)
  have hs : 0 ≤ s := div_nonneg hS hst.le
  have ht' : 0 ≤ t := div_nonneg hT hst.le
  have hsum : s + t = 1 := by unfold s t; rw [← add_div, div_self hst.ne']
  let v := s • D.ruleOcc f + t • D.ruleOcc g
  have hv := (Arm.rule_feasible h.1 hR f).combo (Arm.rule_feasible h.1 hR g) hs ht' hsum
  have hmass (i) : ∑ u, v i u = s * D.station f i + t * D.station g i := by
    simp [v, Arm.ruleOcc, sum_add_distrib]
  have hrow : Implements v σ := by
    intro i u
    rw [hmass]
    by_cases hi : i = k
    · subst i
      have hsf : s * D.station f k = a / (S+T) := by
        unfold s
        rw [div_mul_eq_mul_div,show S * D.station f k = a from div_mul_cancel₀ _ (hp _).ne']
      have htg : t * D.station g k = c / (S+T) := by
        unfold t
        rw [div_mul_eq_mul_div,show T * D.station g k = c from div_mul_cancel₀ _ (hp _).ne']
      rw [hsf,htg,← add_div,hac,one_div,inv_mul_eq_div]
      have hu : u = f k ∨ u = g k := by
        generalize f k = p, g k = r at *
        cases p <;> cases r <;> cases u <;> simp_all
      rcases hu with rfl|rfl
      · simpa [v,Arm.ruleOcc,hk] using hsf
      · simpa [v,Arm.ruleOcc,Ne.symm hk] using htg
    · have hni : A.real.index i ≠ ν :=
        fun he => hi (h.2.2.2.injective (he.trans hν.symm))
      have eq : f i = g i := by
        by_contra hfg
        exact hni (h.tie (hf.action i) (hg.action i) hfg)
      rw [h.conditional_off_tie hw ht hσ hf hni]
      by_cases hu : u = g i <;> simp [v,Arm.ruleOcc,eq,hu]
  have he := (Arm.mixed_balanced h.1 hw hσ).unique (Arm.mixed_positive h.1 hR σ)
    (Arm.mixed_balanced h.1 hv hrow)
  refine ⟨s,t,hs,ht',hsum,?_⟩
  change w = v
  funext i u
  rw [hσ i u,hrow i u,show ∑ a, w i a = ∑ a, v i a from congrFun he i]

end RationalArm.good
end Competing
