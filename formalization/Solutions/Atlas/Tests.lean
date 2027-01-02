module
public import Solutions.Atlas.Ticket

/-! Primitive recursive tests on the raw arrays. No step reads a real
input, including the test for bracketing the irrational quota. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
namespace Competing.Atlas
open Alg
variable {X U : Type} [Primcodable U] {u : X → U}
  {d k : X → ℕ} {x y : ∀ p, V (d p)} {q s r : X → ℝ} {l : X → Rows}
  {a : X → ℚ} {v : X → List ℚ}

theorem side_test (hr : QR u r) (hq : QR u q) (hs : QR u s) :
    Test u (fun p => Side (r p) (q p) (s p)) := by
  have ht := QR.four.mul hr
  refine ((hq.eq QR.zero).and (hs.eq QR.zero)).or (((QR.zero.lt hq).and (ht.lt hs)).or
    ((hq.lt QR.zero).and (hs.lt ?_)))
  exact (QR.zero.minus ht).congr fun _ => zero_sub _

theorem safe_test (hr : QR u r) (hq : QR u q) (hx : VR u x) (hs : QR u s) (hy : VR u y) :
    Test u (fun p => Safe (r p) (q p) (x p) (s p) (y p)) := by
  apply hy.valid.and
  apply hx.1.enumFin.all
  intro Y W _ w f i hf hi
  have ht := hr.sub f hf
  have ha := hq.sub f hf
  have hb := hs.sub f hf
  have hm := hx.sub f hf
  have hn := hy.sub f hf
  exact ((QR.four.mul ht).lt (hn.get hi)).and
    ((side_test ht (ha.minus (hm.before hi)) (hb.minus (hn.before hi))).and
      (side_test ht (ha.minus (hm.through hi)) (hb.minus (hn.through hi))))

theorem perm_test (hl : PR u l) : Test u (fun p => permutes (l p)) := by
  have hn := hl.fst
  have hv := hl.snd.snd.snd
  unfold permutes
  apply Test.and
  · apply hn.enumFin.all
    intro Y W _ w f i hf hi
    exact ((hv.sub f hf).get hi 0).nlt (hn.sub f hf)
  apply hn.enumFin.all
  intro Y W _ w f i hf hi
  apply (hn.sub f hf).enumFin.all
  intro Z T _ z g j hg hj
  have hv' := (hv.sub f hf).sub g hg
  have hi' := hi.sub g hg
  exact ((hv'.get hi' 0).eq (hv'.get hj 0)).imp
    ((hi'.eq hj).congr fun _ => Fin.ext_iff.symm)

theorem below (ha : PR u a) : Test u (fun p => (a p:ℝ) < boundaryLimit) := by
  have h := ((PR.const 2).mul (ha.mul ha)).lt (.const 1)
  exact ((ha.lt (.const 0)).or h).congr fun _ => by
    rw [lt_limit]; norm_cast

theorem above (ha : PR u a) : Test u (fun p => boundaryLimit < (a p:ℝ)) := by
  exact (below ha).not.congr fun _ =>
    not_lt.trans ⟨fun h => h.lt_of_ne (boundaryLimit_irr.ne_rat _),le_of_lt⟩

theorem affine (hd : PR u d) (hl : PR u l) (h : ∀ p, permutes (l p)) (hq : QR u q)
    {i : ∀ p, Fin (l p).1} (hi : PR u (fun p => (i p).val)) :
    VR u (fun p => (read (d p) (h p)).site (q p) (i p)) := by
  have hv := hd.site hl.snd.fst hi
  have hw := hd.site hl.snd.snd.fst hi
  refine ⟨hd,?_⟩
  intro Y W _ w f j hf hj
  exact (hv.2 f j hf hj).add ((hq.sub f hf).mul (hw.2 f j hf hj))

theorem site_name (hd : PR u d) (hv : PR u v) {i : ∀ p, Fin (k p)}
    (hi : PR u (fun p => (i p).val)) :
    PR u (fun p => vecCode (siteTable (d p) (k p) (v p) (i p))) := by
  apply hd.ofFn
  intro Y W _ w f j hf hj
  exact ((hv.sub f hf).get ((hi.sub f hf).pair hj).enc 0).qname

theorem encode_test (hd : PR u d) (hl : PR u l) :
    PR u (fun p => rowCode (d p) (l p)) := by
  apply PR.enc
  apply hl.fst.ofFn
  intro Y W _ w f i hf hi
  have hv := hl.sub f hf
  have he := hd.sub f hf
  exact (site_name he hv.snd.fst hi).pair ((site_name he hv.snd.snd.fst hi).pair
    (hv.snd.snd.snd.get hi 0))

theorem core_test {A : ∀ p, RationalArm (d p)} {n : X → ℕ} {m : X → List ℚ}
    (ha : PR u (fun p => (A p).code)) (hl : PR u l) (h : ∀ p, permutes (l p))
    (hq : QR u q) (hs : QR u s) (hr : QR u r)
    (hn : PR u n) (hv : PR u v) (hm : PR u m) :
    Test u (fun p => core (A p).real (read (d p) (h p)) (q p) (s p) (r p) (n p) (v p) (m p)) := by
  have hd := ha.dim
  have he := hl.fst.enumFin
  have hh := hr.div QR.two
  refine (QR.zero.lt hr).and (((hd.flowL.nr.mul (hs.minus hq)).lt (hd.radius hn)).and
    (Test.and ?_ (Test.and ?_ (ha.mesh hq hh hl.fst hv hn hm))))
  · apply he.all
    intro Y W _ w f i hf hi
    have ht := hr.sub f hf
    have hA := ha.sub f hf
    have hb := hl.sub f hf
    have hc := hd.sub f hf
    have hp := hq.sub f hf
    have hu := hs.sub f hf
    have hx := affine hc hb (fun y => h (f y)) hp hi
    have hy := affine hc hb (fun y => h (f y)) hu hi
    let j := fun y => perm (h (f y)) (i y)
    have hj : PR w (fun y => (j y).val) := hb.snd.snd.snd.get hi 0
    exact (safe_test ht hp hx hp hx).and ((safe_test ht hp hx hu hy).and
      (((hx.fluid hp hA).eq (affine hc hb (fun y => h (f y)) hp hj)).and
      (((hy.fluid hu hA).eq (affine hc hb (fun y => h (f y)) hu hj)).and
      (((hx.tv hy).lt (hh.sub f hf)).and (hx.eq (hc.site (hv.sub f hf) hi))))))
  apply he.all
  intro Y W _ w f i hf hi
  apply (he.sub f hf).all
  intro Z T _ z g j hg hj
  let m := f ∘ g
  have hz := hf.sub g hg
  have hb := hl.sub m hz
  have hc := hd.sub m hz
  have hp := hq.sub m hz
  have hi' := hi.sub g hg
  have hx := affine hc hb (fun y => h (m y)) hp hi'
  have hy := affine hc hb (fun y => h (m y)) hp hj
  have h6 : QR z (fun _ => 6) := (QR.four.add QR.two).congr fun _ => by norm_num
  exact ((hi'.eq hj).not.congr fun _ => not_congr Fin.ext_iff.symm).imp
    (((hc.flowL.nr.add h6).mul (hr.sub m hz)).lt (hx.tv hy))

end Competing.Atlas
