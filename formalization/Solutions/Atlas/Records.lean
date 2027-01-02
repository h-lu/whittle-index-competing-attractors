module
public import Solutions.Atlas.Iterate
public import Solutions.Reduction.Quotas

/-! Supplement the exhaustive discovery of a frame by least periods
validated by exact iteration, and compute the masses and rewards. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
namespace Competing
namespace Alg.Records

abbrev Ticket := Discovery.Witness × List ℕ

def valid (p : Quota) (t : Ticket) :=
  Discovery.test p t.1 ∧ ∀ i, p.A.real.period p.q (sitesR p.d t.1.1 t.1.2.1 i) (t.2.getD i.val 0)

def entry (p : Quota) (t : Ticket) (i : Fin t.1.1) : SiteRecord p.d :=
  let x := sitesR p.d t.1.1 t.1.2.1 i
  (siteTable p.d t.1.1 t.1.2.1 i, t.2.getD i.val 0,
   fun j => toRat (z p.q x j true), fun j => toRat (z p.q x j false),
   toRat (p.A.real.priorityReward p.q x))

def table (p : Quota) (t : Ticket) := List.ofFn (entry p t)
def answer (p : Quota) (t : Ticket) := (table p t).map recordCode

theorem complete (p : Quota) (hf : p.A.real.finiteChain p.q) : ∃ t, valid p t := by
  obtain ⟨w,h⟩ := Discovery.complete p hf
  choose f he using h.1.cycle
  refine ⟨(w,List.ofFn f),h,fun i => ?_⟩
  simpa only [List.getD_eq_getElem?_getD,List.getElem?_ofFn,dite_eq_left i.isLt,
    Option.getD_some] using he i

theorem sound (p : Quota) (t : Ticket) (h : valid p t) :
    siteAnswer p.A.real p.q ((table p t).map Prod.fst) ∧
    ∀ r ∈ table p t, let x := realVec r.1
      p.A.real.period p.q x r.2.1 ∧
      (∀ i, z p.q x i true = r.2.2.1 i ∧ z p.q x i false = r.2.2.2.1 i) ∧
      p.A.real.priorityReward p.q x = r.2.2.2.2 := by
  constructor
  · rw [table,List.map_ofFn]
    exact (Discovery.sound _ _ h.1).2
  · intro r hr
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hr
    let u := fun _ : Unit => 0
    let x := sitesR p.d t.1.1 t.1.2.1 i
    have hx : VR u (fun _ => x) := (PR.const p.d).vr (PR.const _)
    have hq := (PR.const (u := u) p.q).qr
    have hz (j : State p.d) (a : Bool) :=
      (hx.occupation hq (i := fun _ => j) (.const j.val) (.const a)).recover ()
    have hv := (hx.reward hq (A := fun _ => p.A) (.const p.A.code)).recover ()
    exact ⟨h.2 i,fun j => ⟨(hz j true).symm,(hz j false).symm⟩,hv.symm⟩

variable {X U : Type} [Primcodable U] {u : X → U} {p : X → Quota} {t : X → Ticket}

theorem check (hp : PR u (fun x => (p x).data)) (ht : PR u t) :
    Test u (fun x => valid (p x) (t x)) := by
  refine (Discovery.checked.sub (fun x => (p x,(t x).1)) (hp.pair ht.fst)).and ?_
  apply ht.fst.fst.enumFin.all
  intro Y W _ v s i hs hi
  have ha : PR v (fun y => (p (s y)).A.code) := (hp.sub s hs).fst
  have hq : PR v (fun y => (p (s y)).q) := (hp.sub s hs).snd.unname
  have hw := ht.sub s hs
  exact (ha.dim.site hw.fst.snd.fst hi).period hq.qr ha (hw.snd.get hi 0)

theorem output (hp : PR u (fun x => (p x).data)) (ht : PR u t) :
    PR u (fun x => answer (p x) (t x)) := by
  simp only [answer,table,List.map_ofFn]
  apply ht.fst.fst.ofFn
  intro Y W _ v s i hs hi
  have ha : PR v (fun y => (p (s y)).A.code) := (hp.sub s hs).fst
  have hq : PR v (fun y => (p (s y)).q) := (hp.sub s hs).snd.unname
  have hw := ht.sub s hs
  let x := fun y => sitesR (p (s y)).d (t (s y)).1.1 (t (s y)).1.2.1 (i y)
  have hx : VR v x := ha.dim.site hw.fst.snd.fst hi
  have hv : PR v (fun y => vecCode (siteTable (p (s y)).d (t (s y)).1.1
      (t (s y)).1.2.1 (i y))) := by
    apply ha.dim.ofFn
    intro Z T _ w r j hr hj
    exact ((hw.fst.snd.fst.sub r hr).get ((hi.sub r hr).pair hj).enc 0).qname
  have hz (a : Bool) : PR v (fun y => vecCode fun j =>
      toRat (z (p (s y)).q (x y) j a)) := by
    apply ha.dim.ofFn
    intro Z T _ w r j hr hj
    exact ((hx.sub r hr).occupation (hq.qr.sub r hr) hj (.const a)).coded.qname
  exact hv.pair ((hw.snd.get hi 0).pair ((hz true).pair ((hz false).pair
    (hx.reward hq.qr ha).coded.qname)))

end Alg.Records
open Alg

theorem RationalArm.records {d : ℕ} {A : RationalArm d} {J : Segment}
    (ha : A.good) (hj : J.nontrivial) (hf : ∀ q ∈ J.closed, A.real.finiteChain q) :
    ∃ c : Program, exactList A.real J c := by
  let p := fun q : {q : ℚ // (q:ℝ) ∈ J.closed} =>
    Quota.mk ⟨d,A,ha⟩ q (hj.rat q.property).1 (hj.rat q.property).2
  let u := fun q => nameQ (p q).q
  have h : PR (pairInput (W := Records.Ticket) u) (fun x => (p x.1).data) :=
    (PR.const A.code).pair (PR.input _).fst
  obtain ⟨c,hc⟩ := terminating (u := u) (fun q => Records.valid (p q))
    (fun q => Records.answer (p q)) (Records.check h (PR.input _).snd)
    (Records.output h (PR.input _).snd) (fun q => Records.complete _ (hf _ q.property))
  refine ⟨c,fun q hq => ?_⟩
  obtain ⟨t,ht,hout⟩ := hc ⟨q,hq⟩
  exact ⟨_,hout,Records.sound _ t ht⟩

end Competing
