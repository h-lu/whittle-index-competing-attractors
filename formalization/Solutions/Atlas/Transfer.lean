module
public import Solutions.Atlas.Search
public import Solutions.Neutral.Anchor

/-! The new inner interval can be inserted into the already produced
construction. Re-run the uniform search on its decoded fields and
replace just that pair. No external advice about the interval or list. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
namespace Competing
open Candidate

variable {d n : ℕ} {C : Construction d} {Q : FinChain (State d)} {ρ : ℝ}

theorem Atlas.update {p c : Program} (hp : Prints p (0:ℕ) C.code)
    {I : Segment} {l : ℕ} (hc : Prints c (C.arm.code,C.J.code,C.L) (I.code,l)) :
    ∃ w : Program, Prints w (0:ℕ) ({C with I := I} : Construction d).code := by
  have ha : Computable (fun _ : ℕ => C.code) :=
    printed_total (c := p) (Computable.const (0:ℕ)) (fun _ => hp)
  unfold Construction.code at ha
  have hb := Computable.encode_iff.mp ha
  have hA := Computable.fst.comp hb
  have hJ := Computable.fst.comp (Computable.snd.comp hb)
  have hs := Computable.snd.comp (Computable.snd.comp (Computable.snd.comp hb))
  have hl : Computable (fun _ : ℕ => C.L) :=
    Computable.fst.comp (Computable.snd.comp (Computable.snd.comp (Computable.snd.comp
    (Computable.snd.comp (Computable.snd.comp (Computable.snd.comp (Computable.snd.comp
    (Computable.snd.comp hs))))))))
  have hI : Computable (fun _ : ℕ => (I.code,l)) :=
    printed_total (c := c) (hA.pair (hJ.pair hl)) (fun _ => hc)
  have hm : Computable (fun _ : ℕ => ({C with I := I} : Construction d).code) :=
    Computable.encode.comp (hA.pair (hJ.pair ((Computable.fst.comp hI).pair hs)))
  obtain ⟨w,hw⟩ := Computable_program hm
  exact ⟨w,hw 0⟩

theorem Candidate.transfer.inner (h : transfer C) :
    ∃ I, transfer {C with I := I} ∧ localStructure {C with I := I} := by
  obtain ⟨c,hc⟩ := Atlas.machine
  obtain ⟨t,ht,hp⟩ := hc C h.1.1 h.1.2.2.1 fun _ hq => (h.2.1.1 _ hq).2.2.2.2.2.1
  refine ⟨Atlas.segment t,⟨?_,h.2⟩,Atlas.sound h.1.1 h.1.2.2.1 t ht hp⟩
  obtain ⟨ha,hb,hj,hl,hs,hm,he,p,hp'⟩ := h.1
  exact ⟨ha,hb,hj,hl,hs,hm,he,Atlas.update (C := C) (I := Atlas.segment t) (l := Atlas.rowCode d t.1) hp' hp⟩

theorem Candidate.inner_of_theorem4_2 (h : theorem4_2) : proposition4_3 := by
  obtain ⟨d,C,ht⟩ := h
  obtain ⟨I,hI,hs⟩ := ht.inner
  exact ⟨d,_,hI,hs⟩

theorem Anchor.dynamics (h : Anchor C Q n ρ) (hr : regions C)
    (hf : ∀ q ∈ C.J.closed, C.D.finiteChain q)
    (he : ∀ q ∈ C.J.closed, ∀ x, C.D.chain q x ↔ Competing.simplex x ∧ (C.D.fluid q)^[C.L] x = x) :
    transferDynamics C := by
  refine ⟨fun q hq => ?_,⟨n,C.radius,h.length,h.rad,fun _ hq _ hx => h.landing hq hx le_rfl,
    fun _ _ he hb hb' => h.count he hb hb'⟩,RationalArm.records h.good h.band hf⟩
  obtain ⟨hw,hv,hx,hi⟩ := h.uniqueness hq
  obtain ⟨hp,hn,ha,_⟩ := hr.2.2.2.1 q hq
  exact ⟨hw,hv,hx,hi,⟨C.phase q,hp,hn,ha⟩,hf q hq,he q hq,((hf q hq).phase h.good.1).2⟩

end Competing
