module
public import Solutions.Comparison.Slack

/-! Full benchmark. The supported relaxation, hard value and WIP value
are kept separate even where the first two have equal limits. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter Topology
open scoped Classical
namespace Competing
variable {d : ℕ} {D : Arm d} {q ν : ℝ} {B : Sizes}

theorem Arm.lossOpt_tendsto (hD : D.Stochastic) (hR : D.Recurrent) (hB : along B q)
    (ι : (n : ℕ) → Initial d (B n)) :
    Tendsto (fun n => D.lossOpt (B n) (ι n)) atTop (𝓝 0) := by
  obtain ⟨C,_,h⟩ := uniform_comparison hD hR
  have hN := Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hB.1)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (hN.const_div_atTop C) (fun n => (h _ (ι n)).1) (fun n => (h _ (ι n)).2)

theorem Arm.relaxed_tendsto (hD : D.Stochastic) (hR : D.Recurrent) (hq : q ∈ Set.Icc (0:ℝ) 1)
    (hB : along B q) :
    Tendsto (fun n => D.relaxed (B n).alpha) atTop (𝓝 (D.relaxed q)) := by
  obtain ⟨L,_,hL⟩ := relaxed_lipschitz hD hR
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h := (tendsto_iff_norm_sub_tendsto_zero.mp hB.2).const_mul L
  rw [mul_zero] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun _ => norm_nonneg _) fun n =>
      hL _ ⟨(B n).alpha_pos.le,(B n).alpha_lt.le⟩ q hq

theorem Arm.hard_tendsto (hD : D.Stochastic) (hR : D.Recurrent) (hq : q ∈ Set.Icc (0:ℝ) 1)
    (hB : along B q) (ι : (n : ℕ) → Initial d (B n)) :
    Tendsto (fun n => D.hard (B n) (ι n)) atTop (𝓝 (D.relaxed q)) := by
  simpa only [lossOpt,sub_sub_cancel,sub_zero] using
    (relaxed_tendsto hD hR hq hB).sub (lossOpt_tendsto hD hR hB ι)

theorem Arm.gap_residual_iff (hD : D.Stochastic) (hR : D.Recurrent) (hq : q ∈ Set.Icc (0:ℝ) 1)
    (hν : D.supporting q ν) (hB : along B q) (ι : (n : ℕ) → Initial d (B n)) :
    Tendsto (fun n => D.gap (B n) (ι n)) atTop (𝓝 0) ↔
    Tendsto (fun n => (D.gh ν).1 + ν * (B n).alpha - D.wValue (B n) (ι n))
      atTop (𝓝 0) := by
  have he := ((hB.2.const_mul ν).const_add (D.gh ν).1).sub (hard_tendsto hD hR hq hB ι)
  rw [hν.eq hD hR hq,sub_self] at he
  constructor
  · intro h
    simpa only [gap, sub_add_sub_cancel,add_zero] using he.add h
  · intro h
    simpa only [gap,sub_sub_sub_cancel_left,sub_zero] using h.sub he

namespace Solution
open Candidate

theorem proves_slackCriterion : slackCriterion := by
  intro d D h q hq ν hν B hB ι
  obtain ⟨hD,hR,_⟩ := h
  rw [Arm.gap_residual_iff hD hR (Set.Ioo_subset_Icc_self hq) hν hB ι]
  obtain ⟨l,u,hl,hu,hs⟩ := Arm.slack_range hD hR ν
  have h (ε : ℝ) (hε : 0 < ε) (n : ℕ) := Arm.slack_tail hD hl hu hs (ι n) hε
  constructor
  · intro ht ε hε
    have he := ht.div_const (l * ε)
    rw [zero_div] at he
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds he
      (fun n => (h ε hε n).1) (fun n => ?_)
    exact (le_div_iff₀' (mul_pos hl hε)).mpr (h ε hε n).2.1
  · intro ht
    refine tendsto_order.mpr ⟨fun δ hδ => Eventually.of_forall fun n => hδ.trans_le ?_, ?_⟩
    · exact (mul_nonneg (mul_pos hl one_pos).le (h 1 one_pos n).1).trans (h 1 one_pos n).2.1
    · intro δ hδ
      let ε := δ / (2*u)
      have hε : 0 < ε := div_pos hδ (by positivity)
      filter_upwards [(ht ε hε).eventually (gt_mem_nhds hε)] with n hn
      refine (h ε hε n).2.2.trans_lt ?_
      calc
        _ < u * (ε + ε) := mul_lt_mul_of_pos_left (add_lt_add_right hn _) hu
        _ = δ := by unfold ε; field_simp; ring

theorem proves_theorem2_1 : theorem2_1 := ⟨proves_rootComparison,proves_slackCriterion⟩
end Solution
end Competing
