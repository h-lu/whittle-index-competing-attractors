module
public import Solutions.Profile.Evaluate
public import Solutions.Spectrum.Transport

/-! Search for an accurate value, or for a rational whose certified
image is sufficiently close to the requested ordinate. The inverse
uses a dense search and does not decide equality of computable reals. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter Topology Real Function
open scoped Classical
namespace Competing.Gauss
open Spectrum Alg
variable {f : ℝ → ℝ} {M : ℕ}

structure Request where
  q : ℚ
  e : ℚ
  mem : (q:ℝ) ∈ unit
  pos : 0 < e

def key (r : Request) := (nameQ r.q, nameQ r.e)
def evalProgram (f : ℝ → ℝ) := ∃ c : Program, ∀ r : Request, ∃ v : ℚ,
  Prints c (key r) (nameQ v) ∧ |(v:ℝ) - f r.q| ≤ r.e

theorem with_modulus (hm : 0 < M)
    (hf : ∀ x ∈ unit, ∀ y ∈ unit, |f x - f y| ≤ M * |x-y|)
    (ha : evalProgram f) : effectiveScalar U f := by
  have h : PR nameQ (fun q => q/(M:ℚ)) :=
    (PR.input nameQ).unname.div (.const _)
  obtain ⟨c,hc⟩ := h.qname.program
  obtain ⟨p,hp⟩ := ha
  simp only [closed_U,effectiveScalar]
  refine ⟨p,c,fun q e hq he => hp ⟨q,e,hq,he⟩,fun e he =>
    ⟨_,div_pos he (Nat.cast_pos.mpr hm),hc e,?_⟩⟩
  intro x hx y hy hxy
  rw [Rat.cast_div,Rat.cast_natCast] at hxy
  exact (hf x hx y hy).trans ((le_div_iff₀' (Nat.cast_pos.mpr hm)).mp hxy.le)

theorem forward (ha : Approx key (fun r => f r.q)) : evalProgram f := by
  obtain ⟨z,e,⟨v,hv,heq⟩,he,h⟩ := ha
  have hh : QR (pairInput (W := ℕ) key) (fun p => (p.1.e:ℝ)) :=
    (PR.input _).fst.snd.unname.qr
  obtain ⟨c,hc⟩ := terminating (u := key) (W := ℕ)
    (fun r n => e (r,n) ≤ (r.e:ℝ)) (fun r n => nameQ (v (r,n))) (he.le hh) hv.qname
    (fun r => ((h.2 r).eventually (ge_mem_nhds (Rat.cast_pos.mpr r.pos))).exists)
  refine ⟨c,fun r => ?_⟩
  obtain ⟨n,hn,hp⟩ := hc r
  exact ⟨_,hp,by rw [← heq];exact (h.1 (r,n)).trans hn⟩

theorem clamp_in (q : ℚ) : (clamp q:ℝ) ∈ unit :=
  within_values (a := fun _ => clamp q) (fun _ => clamp_mem q) 0

theorem close_input (hm : regular f M) (x : ℝ) (hx : x ∈ unit) {δ : ℝ} (hδ : 0 < δ) :
    ∃ q : ℚ, |f (clamp q) - f x| < δ := by
  have hm' : (0:ℝ) < M := Nat.cast_pos.mpr hm.1
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (lt_add_of_pos_right x (div_pos hδ hm'))
  have hv := clamp_dist hx q
  rw [Real.dist_eq,abs_of_pos (sub_pos.mpr hq)] at hv
  exact ⟨q,(hm.2 _ (clamp_in q) _ hx).1.trans_lt
    ((lt_div_iff₀' hm').mp (by linarith))⟩

theorem inverse (hm : regular f M) (hb : Set.BijOn f unit unit)
    (ha : Approx (id : ℚ → ℚ) (fun q => f (clamp q))) : evalProgram (invFunOn f unit) := by
  obtain ⟨z,e,hz,he,h⟩ := ha
  let ok := fun r : Request => fun w : ℚ × ℕ =>
    (M:ℝ) * (e w + |z w - (r.q:ℝ)|) ≤ (r.e:ℝ)
  let trial := pairInput (W := ℚ × ℕ) key
  have hp := PR.input trial
  have hq : QR trial (fun p => (p.1.q:ℝ)) := hp.fst.fst.unname.qr
  have hε : QR trial (fun p => (p.1.e:ℝ)) := hp.fst.snd.unname.qr
  have ht : Test trial (fun p => ok p.1 p.2) :=
    (((PR.const M).nr).mul ((he.sub Prod.snd hp.snd).add
      (((hz.sub Prod.snd hp.snd).minus hq).abs))).le hε
  have hm' : (0:ℝ) < M := Nat.cast_pos.mpr hm.1
  have hfull (r) : ∃ w, ok r w := by
    let δ := (r.e:ℝ)/M
    have hd : 0 < δ := div_pos (Rat.cast_pos.mpr r.pos) hm'
    obtain ⟨q,hq⟩ := close_input hm _ (hb.surjOn.mapsTo_invFunOn r.mem) (half_pos hd)
    rw [hb.surjOn.rightInvOn_invFunOn r.mem] at hq
    obtain ⟨n,hn⟩ := ((h.2 q).eventually (gt_mem_nhds (show 0 < δ/4 by positivity))).exists
    refine ⟨(q,n),(le_div_iff₀' hm').mp ?_⟩
    change e (q,n) + |z (q,n) - (r.q:ℝ)| ≤ δ
    have h₀ : |z (q,n) - f (clamp q)| ≤ e (q,n) := h.1 (q,n)
    linarith [abs_sub_le (z (q,n)) (f (clamp q)) (r.q:ℝ)]
  obtain ⟨c,hc⟩ := terminating (u := key) ok (fun _ w => nameQ (clamp w.1)) ht
    (hp.snd.fst.map pr_clamp).qname hfull
  refine ⟨c,fun r => ?_⟩
  obtain ⟨w,hw,hp'⟩ := hc r
  refine ⟨_,hp', (hm.2 _ (clamp_in w.1) _ (hb.surjOn.mapsTo_invFunOn r.mem)).2.trans ?_⟩
  rw [hb.surjOn.rightInvOn_invFunOn r.mem]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ hm'.le) hw
  exact (abs_sub_le _ (z w) _).trans (add_le_add ((abs_sub_comm ..).trans_le (h.1 w)) le_rfl)

end Competing.Gauss
