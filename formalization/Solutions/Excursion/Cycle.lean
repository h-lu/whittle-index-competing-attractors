module
public import Solutions.Excursion.Tube

/-! A full number of cycles has zero corrected deterministic cost.
The comparison is uniform over quotas, phases and all starts in A₁. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter Topology Finset Real Function
open scoped Classical
namespace Competing
open Candidate Support
variable {d : ℕ} {C : Construction d} {b : Budget} {ε : ℝ} {q : ℝ} {x : V d}

theorem FinChain.inside.approx {X : Type*} [Fintype X] {Q : FinChain X} {S : X → Prop}
    {y : X} {n : ℕ} {a e K : ℝ} {f : X → ℝ} (h : Q.inside n y S e)
    (he : e < 1) (hk : 0 ≤ K) (hf : ∀ i, |f i| ≤ K)
    (hs : ∀ i, S i → |f i - a| ≤ ε) :
    |(Q.T^n) f y - a| ≤ ε + (2*K)*e := by
  have hn : ∃ i, S i := by
    by_contra! hh
    have hv : miss S = fun _ => 1 := by ext i; simp [miss,hh]
    rw [inside,hv,pow_const] at h
    exact he.not_ge h
  obtain ⟨i,hi⟩ := hn
  have h₁ := h.upper (c := a+ε) (M := 2*K) (f := f) (by positivity)
    (fun j hj => by linarith [abs_le.mp (hs j hj)])
    (fun j => by linarith [abs_le.mp (hf i),abs_le.mp (hf j),abs_le.mp (hs i hi)])
  have h₂ := h.lower (c := a-ε) (M := 2*K) (f := f) (by positivity)
    (fun j hj => by linarith [abs_le.mp (hs j hj)])
    (fun j => by linarith [abs_le.mp (hf i),abs_le.mp (hf j),abs_le.mp (hs i hi)])
  exact abs_le.mpr (by constructor <;> linarith)

namespace Candidate.regions

theorem cycle_zero (hr : regions C) (ht : transfer C) (hp : prices C)
    (hq : b.alpha ∈ C.J.closed) (hx : x ∈ C.A₁ b.alpha) (m : ℕ) :
    ∑ j ∈ range (C.L*m), (C.D.residualAt b.alpha 0
      ((C.D.fluid b.alpha)^[C.time+j] x) - C.cycleCost) = 0 := by
  have ho := hr.site hq
  have h0 := ho.sum_residual ht.1.1.1 (ν := 0) ⟨b.alpha_pos.le,b.alpha_lt.le⟩
    (by rw [ht.flat _ hq,hp.2.2.2.1,zero_mul,add_zero])
  have hh := (hp.2.2.2.2.2.2.2 _ hq).2.2.2
  rw [hh] at h0
  have hc : (C.H b.alpha).card = C.L := (hr.2.2.2.1 _ hq).1.card
  have hs := ho.sum_iters ht.1.1.1 (hr.later hq hx le_rfl)
    (fun y => C.D.residualAt b.alpha 0 y - C.cycleCost) m
  rw [hc,sum_sub_distrib (s := C.H b.alpha),h0] at hs
  simp only [sum_const,nsmul_eq_mul,sub_self,mul_zero] at hs
  simpa only [Nat.add_comm C.time,iterate_add_apply] using hs

theorem approximate (hr : regions C) (ht : transfer C) (k : ℕ) (he : 0 < ε) :
    ∀ᶠ b in budgets C.J.closed, ∀ x : Cell d b, C.costly x → ∀ j ≤ k,
      |((C.stop ht.1.1.1 b).T^j) C.localCost x -
        (C.D.residualAt b.alpha 0 ((C.D.fluid b.alpha)^[j] (Cell.pt x)) - C.cycleCost)| ≤ ε := by
  obtain ⟨r,hr',hs⟩ := C.D.osc_residual C.J.closed isCompact_Icc (half_pos he)
  obtain ⟨c,hc,hh⟩ := hr.stopped_track ht k hr'
  have hv := (budgets.decay C.J.closed hc).const_mul (2*C.K)
  rw [mul_zero] at hv
  filter_upwards [hh,budgets.quota C.J.closed,
    (budgets.decay C.J.closed hc).eventually (gt_mem_nhds one_pos),
    hv.eventually (gt_mem_nhds (half_pos he))] with b hb hq ha hu
  intro x hx j hj
  refine ((hb x hx j hj).approx (ε := ε/2) ha C.K_pos.le
    (Construction.localCost_bound ht) ?_).trans (by linarith)
  intro i hi
  rw [Construction.localCost,ite_eq_right hi.1,C.wCost_eq,sub_sub_sub_cancel_right]
  exact hs _ hq _ _ i.simplex (Arm.iter_simplex ht.1.1.1 _ x.simplex _) hi.2

end Candidate.regions
end Competing
