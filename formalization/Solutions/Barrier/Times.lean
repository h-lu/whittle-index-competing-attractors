module
public import Solutions.Barrier.Entrances
public import Solutions.Rates.Search

/-! Effective bounds for the worst hitting time with the two tolerances
already computed for the stationary-rate certificate. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Real
open scoped Classical
namespace Competing
open Candidate Alg
variable {d : ℕ} {b : Budget} {C : Construction d} {R : Domain d}
  {e γ : ℝ} {w : PassPack} {x y : Cell d b} {z : V d}

namespace Construction.entrances
variable (ha : C.entrances) (hm : twoMinima C) (hg : C.arm.good)
  (hr : regions C) (hl : localStructure C) (hR : R.valid C.D)
  (hq : b.alpha ∈ C.I.closed) (hb : b.alpha ∈ R.set)
  (hz : z ∈ C.H b.alpha) (hx : tv C.π (Cell.pt x) ≤ d/(b.N:ℝ))
  (hy : tv z (Cell.pt y) ≤ d/(b.N:ℝ)) (hw : w.check C.D R e) (hn : w.N ≤ b.N)

include ha hm hg hr hR hq hb hz hx hw hn

theorem cheap_hit (hi : Cell.pt x ∈ C.A₀) (he : 2*e ≤ γ/4)
    (hy : tv z (Cell.pt y) ≤ d/(b.N:ℝ)) (i : Cell d b) :
    ∃ j : Cell d b, (j = y ∨ Cell.isIn C.A₀ j) ∧
      b.decay (γ/4) ≤ (Arm.wChain hg.1 b).hit j w.n i := by
  have hc := (hw.compress hg.1 hg.pos hR hb).gridChange hg.1 hg.pos (hw.accurate hg.pos hn)
  have hs := hw.sandwich hg.1 hg.pos hR hb hn (by
    rw [sub_self,abs_zero]; exact (hw.accurate hg.pos hn).pos)
  rcases ha.zero hm hg hq hz i.simplex with hp|hp
  · refine ⟨_,Or.inr hi,(b.decay_anti.antitone ?_).trans (hs i x).1⟩
    linarith [hc.endpt hr.2.2.1 hx i]
  refine ⟨_,Or.inl rfl,(b.decay_anti.antitone ?_).trans (hs i y).1⟩
  linarith [hc.endpt ((hm _ hq).2.2.2.2.1.1.simplex hg.1 hz) hy i]

theorem time_upper (hi : Cell.pt x ∈ C.A₀) :
    C.T₀ b * b.decay (C.B₁ b.alpha + 2*e) ≤ b.decay (-e) := by
  have hA := hw.accurate hg.pos hn
  have hC := hw.compress hg.1 hg.pos hR hb
  have hc := hC.gridChange hg.1 hg.pos hA
  obtain ⟨m,he,ht⟩ := Construction.worst (C := C) hg.1 b
  have hs := (hw.sandwich hg.1 hg.pos hR hb hn
    (by rw [sub_self,abs_zero]; exact hA.pos) m x).1
  have h := Arm.absorbing hg.1 hg.pos hi
  have hf := h.upper (x := m) (fun j => (ht j).trans_eq he) hi w.n
  have hv := hc.endpt hr.2.2.1 hx m
  have hk : C.D.gridCost b.alpha m x + e ≤ C.B₁ b.alpha + 2*e := by
    linarith [ha.bound hm hg hq hz m.simplex]
  rw [he]
  refine (mul_le_mul_of_nonneg_left ((b.decay_anti.antitone hk).trans hs)
    (h.nonneg m)).trans (hf.trans ?_)
  rw [Budget.decay_neg]
  have hε : (w.γ:ℝ) ≤ e := by
    simp only [PassPack.γ,Rat.cast_div,Rat.cast_ofNat]
    linarith [hC.small,hC.pos]
  exact (add_le_add_left ((hw.large hn).trans
    (mul_le_mul_of_nonneg_right hε b.N_real.le)) _).trans (add_one_le_exp _)

omit ha hx in
include hy hl in
theorem cross {t : ℕ} (ht : t+1 ≤ horizon b w.γ) :
    ∑ j : Cell d b, (if Cell.isIn C.A₀ j then
      (Arm.wChain hg.1 b).hit j (t+1) y else 0) ≤ b.decay (C.B₁ b.alpha - 3*e) := by
  have hA := hw.accurate hg.pos hn
  have hC := hw.compress hg.1 hg.pos hR hb
  have hc := hC.gridChange hg.1 hg.pos hA
  let p := b.decay (C.B₁ b.alpha - 2*e)
  refine le_trans (b := ∑ _ : Cell d b, p) (sum_le_sum fun j _ => ?_) ?_
  · split
    next hj =>
      have hq' := hr.cost hg hm hl hq hz (x := Cell.pt j) hj
      have hh := hc.source ((hm _ hq).2.2.2.2.1.1.simplex hg.1 hz) hy j
      have hs := (hw.sandwich hg.1 hg.pos hR hb hn
        (by rw [sub_self,abs_zero];exact hA.pos) y j).2
      exact ((Arm.wChain hg.1 b).hit_mono _ ht _).trans (hs.trans
        (b.decay_anti.antitone (by linarith : C.B₁ b.alpha - 2*e ≤ C.D.gridCost b.alpha y j - e)))
    exact (b.decay_pos _).le
  rw [sum_const,card_univ,nsmul_eq_mul]
  have hu := hA.card hg.pos (by linarith [hC.small,hC.pos] : (w.τ:ℝ)/4 ≤ e)
  refine (mul_le_mul_of_nonneg_right (le_trans (le_add_of_nonneg_right zero_le_one) hu)
    (b.decay_pos _).le).trans_eq ?_
  rw [← Budget.decay_add]
  congr 1
  ring

end Construction.entrances
end Competing
