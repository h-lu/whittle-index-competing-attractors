module
public import Solutions.Barrier.Evaluation
public import Solutions.Barrier.Bounds

/-! From orbit entrances to two fixed representatives of the attracting
orbits. These estimates refer to the original Whittle chain. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset
open scoped Classical
namespace Competing
open Candidate
variable {d : ℕ} {D : Arm d} {q : ℝ} {x y : V d} {E F : Orbit d}

theorem Arm.free_after (hD : D.Stochastic) (hP : D.positive) (hx : simplex x)
    (hE : D.orbit q E) (hF : D.orbit q F) (hy : y ∈ F) (hz : 0 = D.between q {x} E)
    (he : D.between q E F = 0) : D.passage q x y = 0 := by
  obtain ⟨z,hz'⟩ := hE.nonempty
  rw [hE.to_eq hD hP hx hz'] at hz
  rw [hE.between_eq hF hD hP hz' hy] at he
  exact le_antisymm ((passage_triangle hD hP q hx (hE.simplex hD hz')
    (hF.simplex hD hy)).trans_eq (by rw [← hz,he,zero_add])) (passage_nonneg hD hP ..)

variable {C : Construction d}

theorem Construction.entrances.zero (ha : C.entrances) (hm : twoMinima C) (hg : C.arm.good)
    (hq : q ∈ C.I.closed) (hy : y ∈ C.H q) (hx : simplex x) :
    C.D.passage q x C.π = 0 ∨ C.D.passage q x y = 0 := by
  obtain ⟨hf,_,_,hp,hh,_⟩ := hm q hq
  obtain ⟨E,hE,hz⟩ := (hf.min_zero hg.1 hg.pos hx).1
  exact (ha q hq E hE).imp (Arm.free_after hg.1 hg.pos hx hE hp (mem_singleton_self _) hz)
    (Arm.free_after hg.1 hg.pos hx hE hh.1 hy hz)

theorem Construction.entrances.bound (ha : C.entrances) (hm : twoMinima C) (hg : C.arm.good)
    (hq : q ∈ C.I.closed) (hy : y ∈ C.H q) (hx : simplex x) :
    C.D.passage q x C.π ≤ C.B₁ q := by
  obtain ⟨_,_,_,hp,hh,_⟩ := hm q hq
  rcases ha.zero hm hg hq hy hx with h|h
  · exact h.trans_le (Arm.between_nonneg hg.1 hg.pos ..)
  have he := hh.1.between_eq hp hg.1 hg.pos hy (mem_singleton_self _)
  exact (Arm.passage_triangle hg.1 hg.pos q hx (hh.1.simplex hg.1 hy)
    (hp.simplex hg.1 (mem_singleton_self _))).trans_eq (by rw [h,zero_add]; exact he.symm)

theorem Candidate.regions.free (hr : regions C) (hg : C.arm.good)
    (hq : q ∈ C.J.closed) (hx : x ∈ C.A₀) : C.D.passage q x C.π = 0 := by
  obtain ⟨hp,_,_,_,_,hh,_⟩ := hr.2.2.2.1 q hq
  have ht := Arm.passage_iter hg.1 hg.pos q hx.1 (Nat.mul_pos hr.2.1 hp.2.1)
  rw [(hh _ hx).2.2.1] at ht
  exact ht

theorem Candidate.regions.cost (hr : regions C) (hg : C.arm.good) (hm : twoMinima C)
    (hl : localStructure C) (hq : q ∈ C.I.closed) (hy : y ∈ C.H q)
    (hx : x ∈ C.A₀) : C.B₁ q ≤ C.D.passage q y x := by
  obtain ⟨_,_,_,hp,hh,_⟩ := hm q hq
  have hb := Arm.passage_triangle hg.1 hg.pos q (hh.1.simplex hg.1 hy) hx.1 hr.2.2.1
  rw [hr.free hg (C.J.inside_closed (hl.2.1 hq)) hx,add_zero] at hb
  exact (hh.1.between_eq hp hg.1 hg.pos hy (mem_singleton_self _)).trans_le hb

variable {b : Budget} {e : ℝ}
theorem Arm.GridChange.source (hc : D.GridChange q b e)
    {a : Cell d b} (hx : simplex x) (ht : tv x (Cell.pt a) ≤ d/(b.N:ℝ)) (y : Cell d b) :
    D.passage q x (Cell.pt y) ≤ D.gridCost q a y + e := by
  have hh := hc _ _ _ _ hx y.simplex a.simplex y.simplex ht (by rw [tv_self]; positivity)
  unfold gridCost
  linarith [abs_le.mp hh]

theorem Arm.GridChange.endpt (hc : D.GridChange q b e)
    {a : Cell d b} (hx : simplex x) (ht : tv x (Cell.pt a) ≤ d/(b.N:ℝ)) (y : Cell d b) :
    D.gridCost q y a ≤ D.passage q (Cell.pt y) x + e := by
  have hh := hc _ _ _ _ y.simplex hx y.simplex a.simplex (by rw [tv_self]; positivity) ht
  unfold gridCost
  linarith [abs_le.mp hh]

end Competing
