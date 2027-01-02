module
public import Solutions.Passage.Read

/-! Programs for passage tolerances. The modulus and size searches
are uniform in the arm, domain and requested accuracy. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Real Finset Filter Topology
open scoped Classical
namespace Competing.Alg

namespace PR
variable {X U : Type} [Primcodable U] {u : X → U} {d : X → ℕ}
  {A : ∀ x, RationalArm (d x)} {R : ∀ x, Domain (d x)} {w : X → PassPack} {η : X → ℝ}

theorem passData (h : PR u w) : PR u (fun x => PassPack.equiv (w x)) :=
  h.map (Primrec.of_equiv (e := PassPack.equiv))

theorem passGamma (h : PR u w) : PR u (fun x => (w x).γ) :=
  h.passData.snd.snd.fst.div (const 4)

theorem rateTest (ha : PR u (fun x => (A x).code)) {t e : X → ℝ} {N : X → ℕ}
    (ht : QR u t) (he : QR u e) (hn : PR u N) :
    Test u (fun x => PassPack.rateTest (A x).real (t x) (e x) (N x)) := by
  have hu := (ht.div QR.four).square
  have hd := ha.dim.nr
  exact ((const 0).nlt hn).and ((QR.zero.lt he).and
    (((ha.stepMod.square.mul (he.add (QR.two.mul (hd.div hn.nr)))).le hu).and
      ((QR.four.mul ((ha.stepConstant.add hd).add QR.one)).square.le (hu.mul hn.nr))))

theorem passCheck (ha : PR u (fun x => (A x).code)) (hr : PR u (fun x => (R x).code))
    (he : QR u η) (hw : PR u w) :
    Test u (fun x => (w x).check (A x).real (R x) (η x)) := by
  have h := hw.passData
  have hm := h.fst
  have hv := hm.meshData
  have hk := hv.fst
  have hε := h.snd.fst
  have ht := h.snd.snd.fst
  have hn := h.snd.snd.snd.fst
  have hN := h.snd.snd.snd.snd.fst
  have hδ := h.snd.snd.snd.snd.snd
  have hB := hm.meshB ha.dim
  have hu := hm.meshU ha.dim
  have hb := he.div QR.four
  have length := (QR.one.add hB).add ((hB.add QR.one).mul
    (hk.nr.add ((ha.amp.add QR.one).div hu.square)))
  apply (ha.meshCheck hr hm).and
  refine Test.and ?_ (Test.and ?_ (Test.and ?_ (Test.and ?_ ?_)))
  · exact ((const 0).lt hε).and
      (((ha.stepMod.square.mul (QR.two.mul hv.snd.fst.qr)).le hε.qr.square).and
        ((hk.nr.mul hε.qr).le hb))
  · exact ((const 0).nlt hn).and (length.le hn.nr)
  · exact ((const 0).lt ht).and ((ht.le (const 1)).and
      ((ht.qr.le hu.square).and (((hn.nr.add QR.one).mul ht.qr).le hb)))
  · exact ha.rateTest ht.qr hδ.qr hN
  · exact hn.nr.le (hw.passGamma.qr.mul hN.nr)

end PR
namespace PassPack

def output (w : PassPack) := (w.n,w.N,nameQ w.γ,nameQ w.δ)
def ok (p : Query) (w : PassPack) := w.check p.A.real p.R p.η
abbrev trial := pairInput (W := PassPack) Query.data

theorem tested : Test trial (fun x => ok x.1 x.2) := by
  have h := PR.input trial
  have ha : PR trial (fun x => rateInput x.1.A x.1.R) := h.fst.fst
  have he : PR trial (fun x => x.1.η) := h.fst.snd.unname
  exact ha.ratePair.fst.passCheck ha.ratePair.snd he.qr h.snd

theorem out : PR trial (fun x => x.2.output) := by
  have hw := (PR.input trial).snd
  have h := hw.passData.snd.snd.snd
  exact h.fst.pair (h.snd.fst.pair (hw.passGamma.qname.pair h.snd.snd.qname))

theorem has (p : Query) : ∃ w, ok p w :=
  complete p.valid p.good.1 (by exact_mod_cast p.pos)

theorem program : ∃ c : Program, ∀ p : Query,
    ∃ w, ok p w ∧ Prints c p.data w.output :=
  terminating (u := Query.data) ok (fun _ w => w.output) tested out has

theorem modulusProgram : ∃ c : Program, ∀ p : Query,
    ∃ w, ok p w ∧ Prints c p.data (nameQ w.δ) :=
  terminating (u := Query.data) ok (fun _ w => nameQ w.δ) tested out.snd.snd.snd has

end PassPack
end Competing.Alg
