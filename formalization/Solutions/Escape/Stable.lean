module
public import Solutions.Escape.Terminal

/-! Terminal orbits are Lyapunov stable with the starting phase
fixed. First control the distance to the entire finite recurrent
set using the passage modulus. Then use phase separation. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter Topology Function
namespace Competing.Arm
variable {d : ℕ} {D : Arm d} {q : ℝ} {x y z : V d}


def StableAt (D : Arm d) (q : ℝ) (x : V d) : Prop :=
  ∀ r : ℝ, 0 < r → ∃ e > (0:ℝ), ∀ y, simplex y → tv y x < e →
    ∀ n : ℕ, tv ((D.fluid q)^[n] y) ((D.fluid q)^[n] x) < r

namespace Terminal
variable (h : D.Terminal q x) (hf : D.finiteChain q) (hD : D.Stochastic) (hP : D.positive)
include h hD hP

theorem small {r : ℝ} (hr : 0 < r) :
    ∃ e > (0:ℝ), ∀ y, simplex y → D.passage q x y < e →
      ∃ z, D.chain q z ∧ tv y z < r := by
  by_contra! hh
  choose u hu hp hd using fun n => hh _ (meshError_pos n)
  obtain ⟨z,hz,φ,hφ,ht⟩ := (simplex_compact d).tendsto_subseq hu
  have hs := tendsto_tv_self ht
  have he : Tendsto (fun k => meshError (φ k) + 2*(D.stepMod * Real.sqrt (tv (u (φ k)) z)))
      atTop (𝓝 0) := by
    simpa using (meshError_tendsto.comp hφ.tendsto_atTop).add
      (((Real.continuous_sqrt.tendsto _).comp hs).const_mul D.stepMod |>.const_mul 2)
  have hz' : D.passage q x z = 0 := by
    refine le_antisymm (ge_of_tendsto' he fun k => ?_) (passage_nonneg hD hP ..)
    have hb := passage_change_le hD hP q h.1.1 (hu (φ k)) h.1.1 hz
      (by rw [tv_self];exact tv_nonneg ..) le_rfl le_rfl
    linarith only [hp (φ k),hb]
  obtain ⟨k,hk⟩ := (hs.eventually (gt_mem_nhds hr)).exists
  exact (hd _ z (h.2 _ hz hz')).not_gt hk

include hf
theorem stable : D.StableAt q x := by
  intro r hr
  obtain ⟨a,ha,hsep⟩ := finite_sep hf
  let b := min r (a/((flowL d:ℝ)+1))
  have hb : 0 < b := lt_min hr (by positivity)
  have hb' : b*((flowL d:ℝ)+1) ≤ a := (le_div_iff₀ (by positivity)).mp (min_le_right ..)
  obtain ⟨δ,hδ,hnear⟩ := h.small hD hP hb
  have he : Tendsto (fun k => 2*(D.stepMod * Real.sqrt (meshError k))) atTop (𝓝 0) := by
    simpa using (((Real.continuous_sqrt.tendsto _).comp meshError_tendsto).const_mul
      D.stepMod |>.const_mul 2)
  obtain ⟨k,hk,hk'⟩ := ((he.eventually (gt_mem_nhds hδ)).and
    (meshError_tendsto.eventually (gt_mem_nhds hb))).exists
  refine ⟨_,meshError_pos k,fun y hy hy' n => ?_⟩
  have hcost : D.passage q x y < δ := by
    obtain ⟨_,hp⟩ := hf.period hD h.1
    have hzero := passage_iter hD hP q h.1.1 hp.2.1
    rw [hp.2.2.1] at hzero
    have h₀ := passage_change_le (δ := meshError k) hD hP q h.1.1 h.1.1 h.1.1 hy
      (by rw [tv_self];exact (meshError_pos k).le) (by rw [tv_symm];exact hy'.le) le_rfl
    rw [hzero,sub_zero] at h₀
    exact h₀.trans_lt hk
  suffices tv ((D.fluid q)^[n] y) ((D.fluid q)^[n] x) < b from this.trans_le (min_le_left ..)
  induction n with
  | zero => exact hy'.trans hk'
  | succ n ih =>
    have hv := iter_simplex hD q hy (n+1)
    have hp : D.passage q x ((D.fluid q)^[n+1] y) < δ := by
      refine (passage_triangle hD hP q h.1.1 hy hv).trans_lt ?_
      rw [passage_iter hD hP q hy (Nat.succ_pos _),add_zero]
      exact hcost
    obtain ⟨z,hz,ht⟩ := hnear _ hv hp
    have heq : z = (D.fluid q)^[n+1] x := by
      by_contra hne
      have hv := hsep z hz _ (h.iter hD hP (n+1)).1 hne
      have ht' := tv_triangle z ((D.fluid q)^[n+1] y) ((D.fluid q)^[n+1] x)
      rw [tv_symm z ((D.fluid q)^[n+1] y),iterate_succ_apply',iterate_succ_apply'] at ht'
      rw [iterate_succ_apply'] at ht hv
      have hl := (flow_lip hD q _ _).trans (mul_le_mul_of_nonneg_left ih.le (flowL_pos d).le)
      linarith only [ht',ht,hv,hl,hb']
    rwa [← heq]

end Terminal
end Competing.Arm
