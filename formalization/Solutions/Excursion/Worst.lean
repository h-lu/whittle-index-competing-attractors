module
public import Solutions.Excursion.Spread

/-! Near maximality of every costly start, by stopping at either gate. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter Topology Finset Real
open scoped Classical
namespace Competing
variable {d : ℕ} {C : Construction d} {c ε : ℝ}

theorem budgets.subexp (S : Set ℝ) (hc : 0 < c) (he : 0 < ε) (K : ℝ) :
    ∀ᶠ b in budgets S, ∀ T : ℝ, b.decay (-c) ≤ T →
      K * b.decay (-(c/2)) ≤ ε*T := by
  have ht := (decay S (half_pos hc)).const_mul K
  rw [mul_zero] at ht
  filter_upwards [ht.eventually (gt_mem_nhds he)] with b hb
  intro T hT
  have heq : b.decay (-(c/2)) = b.decay (c/2) * b.decay (-c) := by
    rw [← b.decay_add,show c/2+-c = -(c/2) by ring]
  rw [heq,← mul_assoc]
  exact (mul_le_mul_of_nonneg_right hb.le (b.decay_pos _).le).trans
    (mul_le_mul_of_nonneg_left hT he.le)

open Candidate

theorem Candidate.regions.near_worst (hr : regions C) (ht : transfer C) (hp : pulse C)
    (ha : C.allEntrances) (he : 0 < ε) :
    ∀ᶠ b in budgets C.J.closed, ∀ i : Cell d b, C.costly i →
      relative ε (C.wait ht.1.1.1 i) (C.T₀ b) := by
  obtain ⟨c,_,hc,_,hh⟩ := hr.growth ht
  filter_upwards [hr.spread ht (half_pos he),hr.duration ht,hh.eventually,
    ha.durations ht hr hp (half_pos hc),budgets.subexp C.J.closed hc (half_pos he) 1,
    budgets.quota C.J.closed] with b hs hv hg hw hsmall hq
  obtain ⟨hb,_,hm,x,hx⟩ := hv
  have hl := hg.2.1
  rw [← b.decay_neg] at hl
  have hT := (b.decay_pos _).trans_le hl
  intro i hi
  have h1 : ∀ y : Cell d b, C.gate y → C.wait ht.1.1.1 y ≤ C.wait ht.1.1.1 i + ε/2*C.T₀ b := by
    intro y hy
    rcases hy with h|h
    · exact (hb.zero h).trans_le (add_nonneg (hb.nonneg i) (by positivity))
    linarith [hs y (hp.inside hq h) i hi]
  have ht' := hw.1.majorize (K := 1) h1 (fun y _ => sub_le_iff_le_add.mp (hb.step y)) x
  rw [hx] at ht'
  exact abs_le.mpr ⟨by linarith [hw.2 x,hsmall _ hl],
    (sub_nonpos.mpr (hm i)).trans (by positivity)⟩

end Competing
