module
public import Solutions.Barrier.Times

/-! One computable cutoff for the two-sided logarithmic estimate on T₀.
Only the fixed geometry and a finite list for the quota band are needed. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Real
open scoped Classical
namespace Competing
open Candidate Alg
variable {d : ℕ} {b : Budget} {C : Construction d} {R : Domain d}
  {η : ℝ} {s : RatePack}

theorem Budget.log_window {v a e : ℝ} (hl : 1 ≤ b.decay (a-3*e) * v)
    (hu : v * b.decay (a+2*e) ≤ b.decay (-e)) :
    0 < v ∧ |log v / b.N - a| ≤ 3*e := by
  have hv := pos_of_mul_pos_right (zero_lt_one.trans_le hl) (b.decay_pos _).le
  refine ⟨hv,abs_le.mpr ?_⟩
  rw [← Arm.decay_log hv b,← decay_add,← decay_zero b] at hl
  rw [← Arm.decay_log hv b,← decay_add] at hu
  have h1 := Budget.decrease hl
  have h2 := Budget.decrease hu
  unfold Arm.negLog at h1 h2
  rw [neg_div] at h1 h2
  constructor <;> linarith

namespace Construction.entrances
variable (ha : C.entrances) (hm : twoMinima C) (hg : C.arm.good)
  (hr : regions C) (hl : localStructure C)
include ha hm hg hr hl

theorem time_log (hR : R.valid C.D) (hq : b.alpha ∈ C.I.closed)
    (hb : b.alpha ∈ R.set) (hr' : d/(b.N:ℝ) ≤ C.radius)
    (hs : s.check ⟨⟨d,C.arm,hg⟩,R,hR⟩ η) (hN : s.N ≤ b.N) :
    C.D.hitFinite b C.A₀ ∧ 0 < C.T₀ b ∧ |log (C.T₀ b) / b.N - C.B₀ b.alpha| ≤ η := by
  obtain ⟨_,he,_,hε,hw,hv,hwN,hvN,hc,hn⟩ := hs
  have hwN' := hwN.trans hN
  have hvN' := hvN.trans hN
  have hN' : (s.N:ℝ) ≤ b.N := Nat.cast_le.mpr hN
  have hγ : 0 < (s.w.γ:ℝ) := Rat.cast_pos.mpr hw.γpos
  have hj := C.J.inside_closed (hl.2.1 hq)
  obtain ⟨hp,_,hH,hd,_⟩ := hr.2.2.2.1 _ hj
  obtain ⟨x,hx⟩ := hr.2.2.1.roundCell b
  obtain ⟨z,hz⟩ := hH.1.nonempty
  have hzs := hH.1.simplex hg.1 hz
  obtain ⟨y,hy⟩ := hzs.roundCell b
  have hi : Cell.pt x ∈ C.A₀ := ⟨x.simplex,by rw [tv_symm]; exact hx.trans hr'⟩
  have hj' : ¬ Cell.isIn C.A₀ y := fun hh => Set.disjoint_left.mp (hd z hz) hh
    ⟨y.simplex,by rw [tv_symm]; exact hy.trans hr'⟩
  have ha' := Arm.absorbing hg.1 hg.pos hi
  refine ⟨Arm.hits hg.1 ha',?_⟩
  have ht := ha.cheap_hit hm hg hr hR hq hb hz hx hv hvN' hi
    (by linarith : 2*((s.w.γ:ℝ)/8) ≤ (s.w.γ:ℝ)/4) hy
  obtain ⟨t,ht,havoid⟩ := (Arm.wChain hg.1 b).no_visit hγ
    (M := 2*C.D.amp+10)
    (hc.trans (mul_le_mul_of_nonneg_left hN' (sq_nonneg _)))
    (hn.trans (mul_le_mul_of_nonneg_left hN' (half_pos hγ).le)) ht
  have hc := cross hm hg hr hl hR hq hb hz hy hw hwN' ht
  have hcross : C.B₁ b.alpha ≤ C.D.amp := by
    have he := (hm _ hq).2.2.2.1
    exact (hH.1.between_eq he hg.1 hg.pos hz (mem_singleton_self _)).trans_le
      (Arm.passage_cap hg.1 hg.pos b.alpha hzs hr.2.2.1)
  have he' : 0 < (s.e:ℝ) := Rat.cast_pos.mpr he
  have hsmall : C.B₁ b.alpha - 3*s.e ≤ 2*C.D.amp+10 := by
    linarith [Arm.amp_nonneg hg.pos]
  have hlo := ha'.lower hj' (fun i => (havoid i).trans (b.decay_anti.antitone hsmall)) hc
  obtain ⟨_,_,hmax⟩ := Construction.worst (C := C) hg.1 b
  have h1 := hlo.trans (mul_le_mul_of_nonneg_left (hmax y) (b.decay_pos _).le)
  have h2 := ha.time_upper hm hg hr hR hq hb hz hx hw hwN' hi
  obtain ⟨hT,hl'⟩ := Budget.log_window h1 h2
  rw [hm.equal hg ha hq]
  change (8*(s.a.1:ℝ)+12)*s.e ≤ η at hε
  exact ⟨hT,hl'.trans (by nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) s.a.1) he'.le])⟩

end Construction.entrances
end Competing
