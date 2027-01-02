module
public import Solutions.Algorithms.Single
public import Solutions.Optimizer.Pieces

/-! Rational primal and supporting-price witnesses, and how a certified
one-arm gain identifies the Bellman gain in the frozen definitions. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset
namespace Competing
namespace Alg.Charged

theorem gain (p : Charged) {v : ℚ} {h : State p.d → ℚ} (hv : p.mdp.Cert v h) :
    (p.A.real.gh (p.ν : ℝ)).1 = v := by
  obtain ⟨f,_,he,hu⟩ := hv.selector
  let i₀ : State p.d := ⟨0,p.good.1.1⟩
  let bias := vec fun i => (h i : ℝ) - h i₀
  have ho (a) (i) : p.A.real.charged p.ν bias i a =
      (p.mdp.reward i a : ℝ) + (∑ j, (p.mdp.row i a j : ℝ) * h j) - h i₀ := by
    have hr : (p.mdp.reward i a : ℝ) = p.A.real.r a i - p.ν * bit a := by
      cases a <;> simp [mdp,RationalArm.real,bit]
    rw [Arm.charged,hr]
    simp only [bias,dot,vec_apply,Arm.row_apply,mul_sub,sum_sub_distrib,← sum_mul,
      p.good.1.total,one_mul]
    rw [add_sub_assoc]
    rfl
  have hz : p.A.real.Bellman p.ν ((v:ℝ),bias) := by
    refine Arm.bellman_iff.mpr ⟨fun i hi => ?_,fun i a => ?_,f,fun i => ?_⟩
    · have hi' : i = i₀ := Fin.ext hi
      simp [hi',bias]
    · change p.A.real.charged p.ν bias i a ≤ (v:ℝ) + ((h i:ℝ) - h i₀)
      rw [ho,← add_sub_assoc]
      exact sub_le_sub (hu i a trivial) le_rfl
    · change (v:ℝ) + ((h i:ℝ) - h i₀) = p.A.real.charged p.ν bias i (f i)
      rw [ho,← add_sub_assoc,he]
  exact congrArg Prod.fst (hz.gh_eq p.good.1 p.good.standard.2.1)

end Alg.Charged

abbrev OccupationQ (d : ℕ) := State d → Bool → ℚ
variable {d : ℕ} {A : RationalArm d}

def realOcc (z : OccupationQ d) : Occupation d := fun i a => z i a
def payoffQ (A : RationalArm d) (z : OccupationQ d) : ℚ :=
  ∑ i, ∑ a, z i a * A.reward a i

@[simp] theorem cast_payoff (A : RationalArm d) (z : OccupationQ d) :
    (payoffQ A z : ℝ) = A.real.payoffLP (realOcc z) := by
  simp only [payoffQ,Rat.cast_sum,Rat.cast_mul,Arm.payoffLP,realOcc,RationalArm.real]

namespace RationalArm.good

theorem rat_rule (h : A.good) (f : Rule d) :
    ∃ z : OccupationQ d, A.real.ruleOcc f = realOcc z := by
  choose z hz using h.rat_occ f
  exact ⟨z,funext fun i => funext (hz i)⟩

theorem rat_crossing (h : A.good) (f g : Rule d) :
    ∃ c : ℚ, A.real.crossing f g = c := by
  obtain ⟨z,hz⟩ := h.rat_rule f
  obtain ⟨w,hw⟩ := h.rat_rule g
  obtain ⟨a,ha⟩ := h.rat_usage f
  obtain ⟨b,hb⟩ := h.rat_usage g
  exact ⟨(payoffQ A w-payoffQ A z)/(b-a),
    by rw [Arm.crossing,hz,hw,ha,hb,Rat.cast_div,Rat.cast_sub,Rat.cast_sub,
      cast_payoff,cast_payoff]⟩

theorem rat_interpolate (h : A.good) (f g : Rule d) (q : ℚ) :
    ∃ z : OccupationQ d, A.real.interpolate f g q = realOcc z := by
  obtain ⟨z,hz⟩ := h.rat_rule f
  obtain ⟨w,hw⟩ := h.rat_rule g
  obtain ⟨a,ha⟩ := h.rat_usage f
  obtain ⟨b,hb⟩ := h.rat_usage g
  refine ⟨fun i c => (b-q)/(b-a) * z i c + (q-a)/(b-a) * w i c,?_⟩
  funext i c
  simp only [Arm.interpolate,leftWeight,rightWeight,hz,hw,ha,hb,Pi.add_apply,
    Pi.smul_apply,smul_eq_mul,realOcc,Rat.cast_add,Rat.cast_mul,Rat.cast_div,Rat.cast_sub]

theorem rat_primal_dual (h : A.good) {q : ℚ} (hq : (q:ℝ) ∈ Set.Ioo (0:ℝ) 1) :
    ∃ (z : OccupationQ d) (ν : ℚ), A.real.feasibleLP q (realOcc z) ∧
      (payoffQ A z : ℝ) = (A.real.gh ν).1 + ν * (q:ℝ) := by
  obtain ⟨c,f,g,hf,hg,hl,hu⟩ := Arm.bracket h.1 h.standard.2.1 hq.1 hq.2.le
  have hd := hl.trans_le hu
  obtain ⟨z,hz⟩ := h.rat_interpolate f g q
  obtain ⟨ν,hν⟩ := h.rat_crossing f g
  rw [Arm.crossing_eq h.1 h.standard.2.1 hf hg hd] at hν
  obtain ⟨⟨hw,ho⟩,he⟩ := Arm.interval_optimum h.1 h.standard.2.1 hf hg hd ⟨hl.le,hu⟩
  rw [hz] at hw ho
  exact ⟨z,ν,hw,by rw [cast_payoff,ho,he,hν]⟩

end RationalArm.good
end Competing
