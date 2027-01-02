module
public import Solutions.Atlas.Tests

/-! A single terminating search on the promised instances. The code
accepts arm, outer interval and L. Finiteness alone suffices here, so
neither L nor any other information about the construction is needed
to bound the search. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
namespace Competing.Atlas
open Alg

structure Request where
  d : ℕ
  C : Construction d

namespace Request
variable (p : Request)
def data := (p.C.arm.code,p.C.J.code,p.C.L)
abbrev query := pairInput (W := Ticket) data

theorem scale {X U : Type} [Primcodable U] {u : X → U} {p : X → Request} {a : X → ℚ}
    (hp : PR u (fun x => (p x).data)) (ha : PR u a) :
    PR u (fun x => (p x).C.scaleQ (a x)) := by
  have hl : PR u (fun x => (p x).C.J.left) := hp.snd.fst.fst.unname
  have hr : PR u (fun x => (p x).C.J.right) := hp.snd.fst.snd.unname
  exact (PR.const (3/5:ℚ)).add ((ha.minus hl).div ((PR.const 5).mul (hr.minus hl)))

theorem tested : Test query (fun x => accept x.1.C x.2) := by
  have h := PR.input query
  have hl : PR query (fun x => x.1.C.J.left) := h.fst.snd.fst.fst.unname
  have hr : PR query (fun x => x.1.C.J.right) := h.fst.snd.fst.snd.unname
  have ha := h.snd.snd.fst.fst
  have hb := h.snd.snd.fst.snd
  refine (hl.lt ha).and ((hb.lt hr).and ((below (scale (p := Prod.fst) h.fst ha)).and
    ((above (scale (p := Prod.fst) h.fst hb)).and ?_)))
  apply (perm_test h.snd.fst).guard
  let S := {x : Request × Ticket // permutes x.2.1}
  have hg := PR.input (fun x : S => query x.val)
  have hA : PR (fun x : S => query x.val) (fun x => x.1.1.C.arm.code) := hg.fst.fst
  have ht := hg.snd.snd
  exact core_test hA hg.snd.fst (fun x => x.property) ht.fst.fst.qr ht.fst.snd.qr
    ht.snd.fst.fst.qr ht.snd.fst.snd ht.snd.snd.fst ht.snd.snd.snd

theorem output : PR query (fun x => answer x.1.d x.2) := by
  have h := PR.input query
  have ha : PR query (fun x => x.1.C.arm.code) := h.fst.fst
  have ht := h.snd.snd.fst
  exact (ht.fst.qname.pair ht.snd.qname).pair (encode_test ha.dim h.snd.fst)

end Request

theorem machine : ∃ c : Program, ∀ {d} (C : Construction d),
    C.arm.good → C.J.nontrivial → (∀ u ∈ C.J.closed, C.D.finiteChain u) →
    ∃ t, accept C t ∧ Prints c (C.arm.code,C.J.code,C.L) (answer d t) := by
  obtain ⟨c,hc⟩ := Alg.search (u := Request.data) (fun p => accept p.C) (fun p => answer p.d)
    Request.tested Request.output
  exact ⟨c,fun {d} C h hj hf => (hc ⟨d,C⟩).2 ((hc ⟨d,C⟩).1.mpr (complete h hj hf))⟩

theorem discover {d : ℕ} {C : Construction d} (h : C.arm.good) (hj : C.J.nontrivial)
    (hf : ∀ u ∈ C.J.closed, C.D.finiteChain u) :
    ∃ I, Candidate.localStructure {C with I := I} := by
  obtain ⟨c,hc⟩ := machine
  obtain ⟨t,ht,hp⟩ := hc C h hj hf
  exact ⟨_,sound h hj t ht hp⟩

end Competing.Atlas
