module
public import Solutions.Rates.Count

/-! Data searched for in the uniform error guarantee. Two independent
passage tolerances control the long horizon and visits within a block. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Real Finset Filter Topology
open scoped Classical
namespace Competing.Alg

structure RatePack where
  a : Discovery.Witness
  e : ℚ
  w : PassPack
  v : PassPack
  N : ℕ
  deriving Inhabited

namespace RatePack

def equiv : RatePack ≃ Discovery.Witness × ℚ × PassPack × PassPack × ℕ :=
  ⟨fun u => (u.a,u.e,u.w,u.v,u.N),fun x => ⟨x.1,x.2.1,x.2.2.1,x.2.2.2.1,x.2.2.2.2⟩,
    fun _ => rfl,fun _ => rfl⟩

instance : Primcodable RatePack := Primcodable.ofEquiv _ equiv

def δ (s : RatePack) := min s.w.δ s.v.δ

def check (s : RatePack) (p : Rated) (η : ℝ) :=
  Discovery.test p.start s.a ∧ 0 < s.e ∧ s.e ≤ 1 ∧ (8*s.a.1 + 12:ℝ)*s.e ≤ η ∧
  s.w.check p.A.real p.R s.e ∧ s.v.check p.A.real p.R ((s.w.γ:ℝ)/8) ∧
  s.w.N ≤ s.N ∧ s.v.N ≤ s.N ∧
  4*(2*p.A.real.amp + 10) ≤ ((s.w.γ:ℝ)/4)^2 * s.N ∧
  2*((s.v.n:ℝ)+1) ≤ (s.w.γ:ℝ)/2 * s.N

theorem complete (p : Rated) {η : ℝ} (hη : 0 < η) : ∃ s : RatePack, s.check p η := by
  obtain ⟨a,ha⟩ := p.discovery
  obtain ⟨e,he,h1,h2⟩ := small_rat (8*a.1+12) hη one_pos
  obtain ⟨w,hw⟩ := PassPack.complete p.valid p.good.1 (Rat.cast_pos.mpr he)
  have hg : 0 < (w.γ:ℝ) := Rat.cast_pos.mpr hw.γpos
  obtain ⟨v,hv⟩ := PassPack.complete p.valid p.good.1 (div_pos hg (by norm_num : (0:ℝ) < 8))
  obtain ⟨N,hN,hN',hc,hn⟩ := ((eventually_ge_atTop w.N).and ((eventually_ge_atTop v.N).and
    ((nat_large (show 0 < ((w.γ:ℝ)/4)^2 by positivity) (4*(2*p.A.real.amp+10))).and
      (nat_large (half_pos hg) (2*((v.n:ℝ)+1)))))).exists
  exact ⟨⟨a,e,w,v,N⟩,ha,he,by exact_mod_cast h1,h2,hw,hv,hN,hN',hc,hn⟩

namespace check
variable {s : RatePack} {p : Rated} {η q : ℝ} {b : Budget}
  (h : s.check p η)
include h

theorem positive : 0 < s.δ := by
  obtain ⟨_,_,_,_,hw,hv,_⟩ := h
  exact lt_min (Rat.cast_pos.mp hw.2.2.2.2.1.2.1) (Rat.cast_pos.mp hv.2.2.2.2.1.2.1)

theorem apply (hq : q ∈ p.R.set) (hN : s.N ≤ b.N) (hd : |b.alpha - q| < s.δ)
    (ι : Initial p.d b) (y : Cell p.d b) :
    gridError p.A.real q b ι y.val ≤ η := by
  obtain ⟨ha,he,he',hl,hw,hv,hwN,hvN,hc,hn⟩ := h
  have hwN' := hwN.trans hN
  have hvN' := hvN.trans hN
  have hb : (s.N:ℝ) ≤ b.N := Nat.cast_le.mpr hN
  have hg : 0 < (s.w.γ:ℝ) := Rat.cast_pos.mpr hw.γpos
  rw [δ,Rat.cast_min,lt_min_iff] at hd
  have hf := p.valid.finite hq
  obtain ⟨r⟩ := hf.reps p.good.1 b
  have ht := hv.visit p.good.1 p.good.pos p.valid hq hvN' hd.2 r
    (by linarith : 2*((s.w.γ:ℝ)/8) ≤ (s.w.γ:ℝ)/4)
  obtain ⟨t,ht,havoid⟩ := (Arm.wChain p.good.1 b).no_visit hg
    (hc.trans (mul_le_mul_of_nonneg_left hb (sq_nonneg _)))
    (hn.trans (mul_le_mul_of_nonneg_left hb (half_pos hg).le)) ht
  have hA := hw.accurate p.good.pos hwN'
  have hC := hw.compress p.good.1 p.good.pos p.valid hq
  have hε : (s.w.γ:ℝ) ≤ s.e := by
    simp only [PassPack.γ,Rat.cast_div,Rat.cast_ofNat]
    linarith [hC.small,hC.pos]
  have hs := hw.sandwich p.good.1 p.good.pos p.valid hq hwN' hd.1
  have sc : (Arm.wChain p.good.1 b).Scale (p.A.real.massAt ι) b (p.A.real.gridCost q)
      p.A.real.amp s.e r.set s.w.n t := by
    refine ⟨Arm.atom_balanced p.good.1 ι,fun x => p.good.atom_pos x.valid ι,
      ⟨by exact_mod_cast he,by exact_mod_cast he'⟩,
      hA.card p.good.pos (by linarith [hC.small,hC.pos]),?_,
      fun i j => Arm.passage_cap p.good.1 p.good.pos q i.simplex j.simplex,
      fun i j => (hs i j).1,fun i j => ((Arm.wChain p.good.1 b).hit_mono j ht i).trans
        (hs i j).2,havoid⟩
    rw [Budget.decay_neg]
    exact ((hw.large hwN').trans (mul_le_mul_of_nonneg_right hε b.N_real.le)).trans
      ((le_add_of_nonneg_right one_pos.le).trans (add_one_le_exp _))
  exact (r.all hf p.good.1 p.good.pos (hC.gridChange p.good.1 p.good.pos hA)
    (p.start_card hq r ha) sc y).trans hl

omit h in
theorem guarantee {e : ℚ} (h : s.check p e) : rateGuarantee p.A.real p.R.set e s.N s.δ :=
  ⟨h.positive,fun _ hq _ hN hd ι m hm => ⟨p.good.atom_pos hm ι,
    h.apply hq hN hd ι ⟨m,mem_countSet.mpr hm⟩⟩⟩

end check
end RatePack
end Competing.Alg
