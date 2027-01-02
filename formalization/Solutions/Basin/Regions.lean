module
public import Solutions.Basin.Neighborhood

/-! The fixed-time landing map distinguishes all the closed balls.
On the fixed ball the neutral chain gives the additional split,
invariance and finite-count conclusions. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter Topology Function
namespace Competing
variable {n d : ℕ} {C : Construction d} {Q : FinChain (State d)} {ρ q : ℝ}

theorem Arm.attracts_of_lands {D : Arm d} {E : Orbit d} {r : ℝ} (hD : D.Stochastic) (he : D.orbit q E)
    (hr : 0 < r) (hl : ∀ y ∈ E, ∀ x ∈ ball y r, (D.fluid q)^[n] x = y) :
    D.attracting q E := by
  refine ⟨he,r,hr,fun y hy x hx hv => ?_⟩
  have hs := hl y hy x ⟨hx,hv.le⟩
  have ht := hl y hy y ⟨(he.periodic hD hy).1,by simpa using hr.le⟩
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop n] with k hk
  rw [← Nat.sub_add_cancel hk,iterate_add_apply,iterate_add_apply,hs,ht,tv_self]

theorem Anchor.regions (h : Anchor C Q n ρ) (hl : 1 < C.L) (hk : 0 < C.land)
    (ht : n ≤ C.land*C.L)
    (hp : ∀ q ∈ C.J.closed, C.D.period q (C.phase q) C.L ∧ C.H q ≠ {C.π})
    (hg : ∀ q ∈ C.J.closed, ∀ y ∈ C.H q, ∀ x ∈ ball y C.radius, (C.D.fluid q)^[C.land*C.L] x = y) :
    Candidate.regions C := by
  refine ⟨h.radius,hk,h.simplex,fun q hq => ?_,fun _ _ he hb hb' => h.count he hb hb'⟩
  obtain ⟨hv,he⟩ := hp q hq
  have ho : C.D.orbit q (C.H q) := ⟨_,_,hv,rfl⟩
  refine ⟨hv,he,Arm.attracts_of_lands h.good.1 ho h.rad (hg q hq),?_,?_,?_,hg q hq⟩
  · intro y hy
    refine Set.disjoint_left.mpr fun x hx hx' => ?_
    have hh := hv.on_sites h.good.1 hy
    have ha := (hg q hq y hy x hx').symm.trans (h.landing hq hx ht)
    rw [ha] at hh
    exact hh.2.2.2 1 one_pos hl (h.fixed_point hq).2.2.2
  · intro y hy z hz hn
    exact Set.disjoint_left.mpr fun x hx hx' =>
      hn ((hg q hq y hy x hx).symm.trans (hg q hq z hz x hx'))
  intro x hx
  exact ⟨h.stay hq hx,h.split hq hx,h.landing hq hx ht,h.tight hq hx⟩

end Competing
