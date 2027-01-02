module
public import Candidates.WellFormed
public import Solutions.Reuse.HardOptimal
public import Solutions.Reuse.Relaxation
public import Solutions.Reuse.FixedPoint
public import Solutions.Reuse.PriorityMean

/-! Finite-horizon semantics and Cesàro occupation, including multiple closed classes. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Filter Topology
open scoped Classical
namespace Competing
variable {d : ℕ} {D : Arm d} {b : Budget}

theorem RationalArm.good.standard {A : RationalArm d} (h : A.good) : A.real.Standard := by
  refine ⟨h.1, fun f => ⟨1,by decide,fun i j => ?_⟩,?_,h.2.2.2.antitone⟩
  · rw [pow_one, Arm.transition_apply]
    change 0 < (A.transition (f i) i j : ℝ)
    exact_mod_cast h.2.1 (f i) i j
  · intro u v huv i hi
    exact (h.2.2.1 v i).1.mpr (((h.2.2.1 u i).1.mp hi).trans huv.le)

namespace Arm

theorem wip_stationary (hD : D.Stochastic) (ι : Initial d b) :
    ∃ w, (labelledChain hD (topK Fin.val : Pop d b → Move b)).Balanced w ∧
      D.wValue b ι = ∑ x, w x * D.reward x (topK Fin.val x) ∧
      ∀ S : Counts d → Prop, D.μ b ι S = ∑ x, w x * (if S (counts x) then 1 else 0) ∧
        Tendsto (D.visitAverage b ι S) atTop (𝓝 (D.μ b ι S)) := by
  let a : Pop d b → Move b := topK Fin.val
  let Q := labelledChain hD a
  obtain ⟨w,hw,hl⟩ := Q.occupation (fun x => (ι x).toReal)
    (fun _ => ENNReal.toReal_nonneg) (pmf_total ι)
  refine ⟨w, hw, ?_, fun S => ?_⟩
  · change D.upper (Support.deterministic a) ι = _
    rw [upper, chain_cesaro hD]
    exact (hl _).limsup_eq
  · let f : Pop d b → ℝ := fun x => if S (counts x) then 1 else 0
    have he : D.visitAverage b ι S = Q.mix (fun x => (ι x).toReal) f := by
      ext n
      change (∑ t ∈ range n, D.expect (Support.deterministic a) ι t (fun _ x => f x)) / n = _
      simp only [expect, chain_power hD, FinChain.mix, FinChain.avg, Q]
      rw [sum_comm]
      simp only [sum_div, mul_sum, mul_div_assoc]
    have ht := (hl f).congr (congrFun he.symm)
    have hu := ht.limUnder_eq
    refine ⟨hu, ?_⟩
    unfold μ
    rw [hu]
    exact ht

end Arm
namespace Solution
open Candidate

theorem proves_populationLaw : populationLaw := by
  intro d D hD b
  obtain ⟨c,hc,hb⟩ := D.reward_bound b
  exact ⟨fun x a => ⟨Arm.step_nonneg hD x a, Arm.step_total hD x a⟩,
    fun ι σ n => Arm.expect_const hD σ ι n 1,
    ⟨c,fun ι σ n => Arm.cesaro_bound hD σ ι hc hb n⟩,
    fun r hr => ⟨topK_counts r hr, Arm.priority_cesaro hD hr (priority_respects r)⟩⟩

theorem proves_finiteLaw : finiteLaw := by
  intro d D hD
  constructor
  · intro b ι
    obtain ⟨_,_,_,hv⟩ := Arm.wip_stationary hD ι
    exact ⟨Arm.priority_cesaro hD Fin.val_injective (priority_respects Fin.val) ι,
      fun S => (hv S).2, fun x => ⟨wip_counts x,D.count_image x⟩⟩
  · intro hR
    exact ⟨fun ν => ⟨D.gh ν, Arm.gh_bellman hD hR ν, fun _ hz => (hz.gh_eq hD hR).symm⟩,
      fun _ hq => Arm.lp_attained hD hR hq, fun _ => Arm.passive_least hD hR⟩

end Solution
end Competing
