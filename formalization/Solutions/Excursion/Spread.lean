module
public import Solutions.Excursion.Oscillation

/-! The mean waiting times at all costly starts have vanishing
oscillation relative to the maximum over the full count grid. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter Topology Finset Real Function
open scoped Classical
namespace Competing
variable {d : ℕ} {C : Construction d} {q e : ℝ} {x : V d}

theorem FinChain.absorbing.block_diff {X : Type*} [Fintype X] {Q : FinChain X} {B : X → Prop}
    (h : Q.absorbing B) {M : ℝ} (hm : 1 ≤ M) (hu : ∀ i, Q.duration B i ≤ M)
    {x} {n k : ℕ} (hn : n ≤ k) (he : 0 ≤ e)
    (hs : ∀ j < n, Q.inside j x (fun y => ¬B y) e) :
    |Q.duration B x - (Q.T^n) (Q.duration B) x| ≤ k + (2*k:ℝ)*M*e := by
  have h₁ := h.estimate (zero_le_one.trans hm) hu hs
  have h₂ := drift_upper h.step x n
  have h₃ : (n:ℝ) ≤ k := Nat.cast_le.mpr hn
  have hl := mul_le_mul_of_nonneg_right
    (mul_le_mul h₃ (show 1+M ≤ 2*M by linarith) (by linarith) (by positivity)) he
  have hh := mul_nonneg (mul_nonneg (by positivity : (0:ℝ) ≤ 2*k) (zero_le_one.trans hm)) he
  exact abs_le.mpr (by constructor <;> linarith [Nat.cast_nonneg (α := ℝ) n])

namespace Candidate.regions
variable (h : regions C) (ht : transfer C)
include h ht

theorem common_time (hq : q ∈ C.J.closed) (hx : x ∈ C.A₁ q) :
    ∃ n ∈ Set.Icc C.time (C.time+C.L),
      (C.D.fluid q)^[n] x = C.phase q := by
  have hv := h.later hq hx le_rfl
  have hp := (h.2.2.2.1 _ hq).1
  have he : (C.H q).card = C.L := hp.card
  have hy : C.phase q ∈ C.H q := hp.iter_mem 0
  rw [← (h.site hq).sites_of_mem ht.1.1.1 hv,he] at hy
  obtain ⟨j,hj,hh⟩ := mem_image.mp hy
  exact ⟨C.time+j,⟨Nat.le_add_right ..,Nat.add_le_add_left (mem_range.mp hj).le _⟩,
    by rw [Nat.add_comm,iterate_add_apply]; exact hh⟩

theorem spread (he : 0 < e) :
    ∀ᶠ b in budgets C.J.closed, ∀ i : Cell d b, C.costly i → ∀ j : Cell d b, C.costly j →
      C.wait ht.1.1.1 i - C.wait ht.1.1.1 j ≤ e * C.T₀ b := by
  let k := C.time+C.L
  obtain ⟨v,_,hv,_,hh⟩ := h.growth ht
  obtain ⟨u,hu,hu'⟩ := h.block ht k
  obtain ⟨p,hp,hp'⟩ := budgets.small_product C.J.closed hv hu he k (2*k+1) (by positivity) (by positivity)
  filter_upwards [hh.eventually,hu',hp',h.duration ht,budgets.grid C.J.closed d h.radius,
    budgets.quota C.J.closed,Arm.power_free ht.1.1.1 ht.1.1.pos C.J.closed k hp]
    with b hb hblock hsmall hwait hgrid hq hpow
  intro i hi j hj
  obtain ⟨hs,_,hm,_⟩ := hwait
  have hT := (hs.positive (show ¬C.base i from h.disjoint hq hi)).trans (hm i)
  have ht' := hb.2.1
  rw [← b.decay_neg] at ht'
  have hphase := (h.2.2.2.1 _ hq).1
  obtain ⟨y,hy⟩ := hphase.1.roundCell b
  have hy' : C.costly y :=
    ⟨_,hphase.iter_mem 0,y.simplex,by rw [tv_symm];exact hy.trans hgrid.le⟩
  have hv : ∀ i j : Cell d b, C.wait ht.1.1.1 i - C.wait ht.1.1.1 j ≤ C.T₀ b :=
    fun i j => (sub_le_self _ (hs.nonneg j)).trans (hm i)
  apply le_of_mul_le_mul_left _ (b.decay_pos p)
  refine (FinChain.oscillation (Q := Arm.wChain ht.1.1.1 b) (e := b.decay u)
    (K := k+(2*k:ℝ)*C.T₀ b*b.decay u) hy' (b.decay_pos p).le (zero_le_one.trans hT)
    hv ?_ hi hj).trans ?_
  swap
  · linarith [hsmall _ ht']
  intro x hx
  obtain ⟨n,⟨hn,hn'⟩,he⟩ := h.common_time ht hq hx
  have hconf := (hblock x).2 hx
  exact ⟨n,(hconf n hn').2 hn,
    hpow n ⟨(h.time hq).trans_le hn,hn'⟩ x y (by rwa [he]),
    hs.block_diff hT hm hn' (b.decay_pos u).le (fun t ht => (hconf _ (ht.le.trans hn')).1)⟩

end Candidate.regions
end Competing
