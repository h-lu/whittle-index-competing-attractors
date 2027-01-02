module
public import Solutions.Rates.Search

/-! A common grid gives an effective joint modulus, even when the
chosen rational budget is outside the supplied interval. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Real Finset Filter Topology
open scoped Classical
namespace Competing.Alg

def Instance.initial (p : Instance) (b : Budget) : Initial p.d b :=
  PMF.pure (fun _ => ⟨0,p.good.1.1⟩)

namespace RatePack
variable {p : Rated} {q q' η : ℝ} {x y : V p.d} {s : RatePack}

def radius (s : RatePack) := s.δ / 4

namespace check
variable (h : s.check p η)
include h

theorem radius_pos : 0 < s.radius := div_pos h.positive (by norm_num)

omit h in
theorem delta : (s.radius:ℝ) = (s.δ:ℝ)/4 := by simp [radius]

theorem small : (s.e:ℝ) ≤ η := by
  have hp : 0 < (s.e:ℝ) := Rat.cast_pos.mpr h.2.1
  nlinarith [h.2.2.2.1,mul_nonneg (Nat.cast_nonneg (α := ℝ) s.a.1) hp.le]

theorem endpoint (hq : q ∈ p.R.set) (hx : simplex x) (hy : simplex y)
    (ht : tv x y ≤ s.δ) :
    |p.A.real.rate q x - p.A.real.rate q y| ≤ η := by
  have H {a b : V p.d} (ha : simplex a) (hb : simplex b) (he : tv a b ≤ s.δ) :
      p.A.real.rate q a - p.A.real.rate q b ≤ η := by
    have hf := p.valid.finite hq
    obtain ⟨F,hF,_⟩ := (hf.min_zero p.good.1 p.good.pos ha).1
    obtain ⟨E,hE,hv⟩ := Arm.rate_min hf p.good.1 ⟨F,hF⟩ b
    obtain ⟨z,hz⟩ := hE.nonempty
    have hs := hE.simplex p.good.1 hz
    have hu := Arm.rate_le hf p.good.1 hE a
    rw [hE.from_eq p.good.1 p.good.pos hz hb] at hv
    rw [hE.from_eq p.good.1 p.good.pos hz ha] at hu
    have hδ : (s.δ:ℝ) ≤ s.w.δ := Rat.cast_le.mpr (min_le_left ..)
    have hm := h.2.2.2.2.1.modulus p.good.1 p.good.pos p.valid hq hq hs ha hs hb
      (by simpa only [changeSize,sub_self,abs_zero,tv_self,zero_add] using he.trans hδ)
    linarith [abs_le.mp hm,h.small]
  exact abs_sub_le_iff.mpr ⟨H hx hy ht,H hy hx (by rwa [tv_symm])⟩

theorem modulus (hq : q ∈ p.R.set) (hq' : q' ∈ p.R.set) (hx : simplex x) (hy : simplex y)
    (ht : |q-q'| + tv x y < s.radius) :
    |p.A.real.rate q x - p.A.real.rate q' y| ≤ 4*η := by
  have hp : 0 < (s.radius:ℝ) := Rat.cast_pos.mpr h.radius_pos
  obtain ⟨b,hN,hb,hd⟩ := Budget.close (p.valid.inside hq) hp s.N p.d
  obtain ⟨m,hm⟩ := hx.roundCell b
  have hz := delta (s := s)
  have h1 := h.endpoint hq hx m.simplex (by linarith [tv_nonneg x (Cell.pt m)])
  have h2 := h.endpoint hq' hy m.simplex (by
    linarith [tv_triangle y x (Cell.pt m),tv_symm x y,abs_nonneg (q-q'),tv_nonneg x (Cell.pt m)])
  have hb' : |b.alpha - q'| < s.δ := by
    linarith [abs_sub_le b.alpha q q',tv_nonneg x y]
  have g1 := h.apply hq hN (by linarith) (p.initial b) m
  have g2 := h.apply hq' hN hb' (p.initial b) m
  unfold gridError at g1 g2
  unfold Cell.pt at h1 h2
  rw [abs_le] at h1 h2 g1 g2 ⊢
  constructor <;> linarith

end check

abbrev ok (p : Query) (s : RatePack) := s.check p.toRated ((p.η/4:ℚ):ℝ)

theorem has (p : Query) : ∃ s, ok p s :=
  complete p.toRated (Rat.cast_pos.mpr (div_pos p.pos (by norm_num)))

theorem radiusProgram : ∃ c : Program, ∀ p : Query,
    ∃ s, ok p s ∧ Prints c p.data (nameQ s.radius) := by
  have h := PR.input trial
  have hi : PR trial (fun x => x.1.input) := h.fst.fst
  have he : PR trial (fun x => x.1.η) := h.fst.snd.unname
  exact terminating (u := Query.data) ok (fun _ s => nameQ s.radius)
    (hi.rateCheck (he.div (PR.const 4)).qr h.snd)
    (h.snd.rateD.div (PR.const 4)).qname has

end RatePack
end Competing.Alg
