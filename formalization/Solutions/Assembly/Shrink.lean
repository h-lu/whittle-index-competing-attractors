module
public import Solutions.Detector.Quiet

/-! Uniform decay of every data bank in the powered trace, including unselected copies. No assumption on subsequent input digits is used. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Function Filter Topology
open scoped Classical
namespace Competing.Calendar.Assembly
open Machine
variable {I : Type} [Fintype I] {S : Spec I} {k l j : ℕ} {η : ℝ}
namespace Spec
open Wire Line
variable {z : S.Trace} {d t : ℕ → ℝ} {x : Analog}

namespace Powered
variable (H : S.Powered z d t x)
include H

theorem shrink (hj : j*S.cycles ≤ k) (i) : z k (bank i) ≤ discount j := by
  induction j generalizing k i with
  | zero => simpa [discount] using (H.vector k (bank i)).2
  | succ j ih =>
    rw [Nat.succ_mul] at hj
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' (by omega : S.cycles ≤ k)
    rw [H.back,discount_succ]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    have hu : ∀ i, U (S.sourceAt z k i) := fun _ => H.vector ..
    rw [send]
    cases i with
    | scale => exact ih (by omega) .scale
    | weight => exact ih (by omega) .weight
    | data i =>
      rw [root,Form.capped hu]
      exact (min_le_right ..).trans (ih (by omega) .scale)

theorem stopped (hk : 7 ≤ k) (i) : z k (sync i) = S.rest (sync i) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hs (k) : z (k+6) (sync .spread) = 0 := by
    rw [H.spread,H.once,H.twice,H.once,H.no_rise,H.no_rise,H.no_rise,add_zero,add_zero,uz.read]
  cases i
  case ready => rw [H.ready,H.powered];simp [rest]
  case rise => rw [H.no_rise];simp [rest]
  case once => rw [H.once,H.no_rise];simp [rest]
  case twice => rw [H.twice,H.once,H.no_rise];simp [rest]
  case spread =>
    rw [H.spread,H.once,H.twice,H.once,H.no_rise,H.no_rise,H.no_rise,add_zero,add_zero,uz.read]
    simp [rest]
  case middle => rw [H.middle,H.once,H.no_rise];simp [rest]
  case pulse => rw [H.pulse,hs];simp [rest]
  case pick => rw [H.no_pick (by omega) (by omega)];simp [rest]
  case mask =>
    rw [H.mask,hs,H.loaded,zero_sub,read_zero (neg_nonpos.mpr x.property.1)]
    simp [rest]

theorem layer_value (i : Fin S.depth) (e : {e // e ∈ S.library}) (k) :
    z (k+(i.val+1)) (layer i e) = Form.cascade 1 (S.sourceAt z k) (i.val+1) e.val := by
  have ht := H.run.through k (show i.val+1 ≤ S.depth from i.isLt) e.property
  rw [link_succ _ i.isLt e.property] at ht
  exact ht

end Powered

theorem decay_small (he : 0 < η) : ∃ j, discount j < η := by
  have ht : Tendsto discount atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  exact (ht.eventually (gt_mem_nhds he)).exists

end Spec
end Competing.Calendar.Assembly
