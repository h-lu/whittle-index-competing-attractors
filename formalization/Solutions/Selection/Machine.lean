module
public import Solutions.Selection.Discovery

/-! Two semidecision procedures. On a tie neither procedure is
required to stop. A positive comparison is checked at every relevant site. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset
open scoped Classical
namespace Competing
namespace Alg
namespace Discovery

variable {X U : Type} [Primcodable U] {u : X → U} {p : X → Found} {l : X → List Item}

theorem verify (b : Bool) (h : PR u (fun x => (p x).data)) (hl : PR u l) :
    Test u (fun x => (p x).verifies b (l x)) := by
  have hw : PR u (fun x => (p x).w) := h.snd
  have ha : PR u (fun x => (p x).p.A.code) := h.fst.fst
  have hq : PR u (fun x => (p x).p.q) := h.fst.snd.unname
  have hd : PR u (fun x => (p x).rated.input) :=
    (ha.pair ((PR.const (0:ℕ)).pair hq.qname.enc).enc).enc
  unfold Found.verifies
  apply hw.fst.enumFin.all
  intro Y V _ v r i hr hi
  have hA := ha.sub r hr
  have hQ := hq.sub r hr
  have hL := hw.snd.fst.sub r hr
  have hx := hA.dim.site hL hi
  have hs := (hx.fluid hQ.qr hA).eq hx
  have ht := (hl.sub r hr).get hi default
  have he : PR v (fun y => tol ((l (r y)).getD (i y).val default).1) :=
    (PR.const 1).div (ht.fst.rat.add (PR.const 1))
  refine Test.imp ?_ ?_
  · cases b
    · exact hs.not
    · exact hs
  have hV : PR v (fun y => vecCode (siteTable (p (r y)).p.d (p (r y)).w.1
      (p (r y)).w.2.1 (i y))) := by
    apply hA.dim.ofFn
    intro Z W _ w s j hs' hj
    exact ((hL.sub s hs').get ((hi.sub s hs').pair hj).enc 0).qname
  have hg := (hd.sub r hr).pair (hQ.qname.pair (hV.pair he.qname))
  let g := fun y => ((p (r y)).arg (i y) ((l (r y)).getD (i y).val default).1,
    ((l (r y)).getD (i y).val default).2)
  have hm := ht.snd.snd
  exact (RateArg.tested.sub g (hg.pair ht.snd)).and
    (he.lt (hm.snd.snd.snd.div hm.fst.fromPair.1.rat))

abbrev W := Witness × List Item
abbrev query := pairInput (W := W) Quota.data

def accept (b : Bool) (v : Quota) (w : W) :=
  ∃ h : test v w.1, (Found.mk v w.1 h).verifies b w.2

theorem accept_test (b : Bool) : Test query (fun x => accept b x.1 x.2) := by
  have h := PR.input query
  have hd : Test query (fun x => test x.1 x.2.1) :=
    checked.sub (fun x : Quota × W => (x.1,x.2.1)) (h.fst.pair h.snd.fst)
  unfold accept
  apply hd.guard
  let Y := {x : Quota × W // test x.1 x.2.1}
  let f := fun x : Y => Found.mk x.1.1 x.1.2.1 x.property
  have hg := PR.input (fun x : Y => query x.val)
  exact verify (p := f) b (hg.fst.pair hg.snd.fst) hg.snd.snd

theorem machine (b : Bool) : ∃ c : Program, ∀ p : Quota,
    Halts c p.data ↔ p.A.real.finiteChain p.q ∧ p.A.real.strictRates p.q b := by
  obtain ⟨c,h⟩ := search (u := Quota.data) (accept b) (fun _ w => w.1.1)
    (accept_test b) (PR.input query).snd.fst.fst
  refine ⟨c,fun p => (h p).1.trans ?_⟩
  constructor
  · rintro ⟨⟨a,l⟩,ha,hl⟩
    exact ⟨(sound p a ha).1,((Found.mk p a ha).iff_verifies b).mp ⟨l,hl⟩⟩
  · rintro ⟨hf,hs⟩
    obtain ⟨a,ha⟩ := complete p hf
    obtain ⟨l,hl⟩ := ((Found.mk p a ha).iff_verifies b).mpr hs
    exact ⟨(a,l),ha,hl⟩

end Discovery
end Alg

theorem Solution.proves_strictCertificates : Candidate.strictCertificates := by
  obtain ⟨f,hf⟩ := Alg.Discovery.machine false
  obtain ⟨g,hg⟩ := Alg.Discovery.machine true
  refine ⟨f,g,fun d A h q hq hq' p hp => ?_⟩
  let x : Alg.Quota := ⟨⟨d,A,h⟩,q,hq,hq'⟩
  exact ⟨(hf x).trans (and_congr_right (fun hh => h.strict_false hp hh)),
    (hg x).trans (and_congr_right (fun hh => h.strict_true hp hh))⟩

end Competing
