module
public import Solutions.Spectrum.Locate
public import Solutions.Spectrum.Transport

/-! The interval compiler searches jointly for a padding amount, the
bounded evaluation of the tape translator and strict endpoint inequalities.
It never seeks a computation of the input program. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter Topology Encodable
namespace Competing.Spectrum
open Alg Candidate Nat.Partrec.Code
variable {d : ℕ} {C : Construction d}

abbrev W := ℕ × ℕ × ℕ × ℚ × ℚ

def goodCell (C : Construction d) (c p : Program) (w : W) :=
  evaln w.1 c (encode (p,w.2.1)) = some (encode w.2.2.1) ∧
  C.inner w.2.2.1 w.2.2.2.1 w.2.2.2.2

def answer (_ : Program) (w : W) :=
  (nameQ w.2.2.2.1,nameQ w.2.2.2.2)

abbrev trial := pairInput (id : Program → _) (W := W)

theorem goodCell_test (c : Program) : Test trial
    (fun x => goodCell C c x.1 x.2) := by
  have p := PR.input trial
  have w := p.snd
  have a := (p.fst.pair w.snd.fst).enc
  have b := ((w.fst.pair (.const c)).pair a).map primrec_evaln
  exact (b.eq w.snd.snd.fst.enc.some).and
    (C.inner_test w.snd.snd.fst w.snd.snd.snd.fst w.snd.snd.snd.snd)

theorem answer_test : PR trial (fun x => answer x.1 x.2) :=
  let a := (PR.input trial).snd.snd.snd.snd
  a.fst.qname.pair a.snd.qname

theorem locate (hj : C.J.nontrivial) (hi : C.I.nontrivial)
    (hξ : C.quotaAt boundaryLimit ∈ C.I.inside) :
    ∃ make : IntervalCompiler, Computable make ∧ ∀ p,
      ∃ (e : ℕ) (I : Segment), 0 < e ∧ I.nontrivial ∧ I.closed ⊆ C.I.closed ∧
        make p = I.code ∧ (∀ x ∈ I.closed, sameCell e (C.ξ x)) ∧
        ∀ a, computes p a → unitSequence a → emits e a := by
  obtain ⟨T,hT,h⟩ := Solution.proves_compilation
  obtain ⟨c,hc⟩ := Computable_program hT
  obtain ⟨m,hm⟩ := (Construction.inner.eventually hj hξ).exists
  have hex (p : Program) : ∃ w : W, goodCell C c p w := by
    obtain ⟨l,r,he⟩ := hm _ (h p m).1
    obtain ⟨k,hk⟩ := evaln_complete.mp (hc (p,m))
    exact ⟨(k,m,T (p,m),l,r),hk,he⟩
  obtain ⟨prog,hprog⟩ := terminating (u := id) (goodCell C c) answer
    (goodCell_test c) answer_test hex
  choose w hw hpr using hprog
  have hmake : Computable (fun p => answer p (w p)) :=
    printed_total (c := prog) Computable.id hpr
  refine ⟨_,hmake,fun p => ?_⟩
  obtain ⟨hkey,hinner⟩ := hw p
  have he : (w p).2.2.1 = T (p,(w p).2.1) :=
    Prints.unique (c := c) (evaln_sound hkey) (hc _)
  obtain ⟨hn,hs,he'⟩ := hinner.interval hi hj
  refine ⟨_,_,hinner.1,hn,hs,rfl,he',?_⟩
  rw [he]
  exact (h p _).2

theorem compiled (hj : C.J.nontrivial) (hi : C.I.nontrivial)
    (hξ : C.quotaAt boundaryLimit ∈ C.I.inside) (hp : profileLaw C) :
    ∃ make : IntervalCompiler, Computable make ∧
      ∀ p a, computes p a → unitSequence a →
        ∃ (e : ℕ) (I : Segment), I.nontrivial ∧ I.closed ⊆ C.I.closed ∧
          make p = I.code ∧ (∀ x ∈ I.closed, sameCell e (C.ξ x)) ∧
          C.profile '' targetInterval (Tape.h e) = targetInterval a := by
  obtain ⟨hm,hb,hc,_,he⟩ := hp
  change StrictMonoOn C.profile U.closed at hm
  change Set.BijOn C.profile U.closed U.closed at hb
  change ContinuousOn C.profile U.closed at hc
  change effectiveScalar U (Function.invFunOn C.profile U.closed) at he
  rw [closed_U] at hm hb hc he
  obtain ⟨T,hT,h⟩ := backward hm.monotoneOn hc hb he
  obtain ⟨M,hM,h'⟩ := locate hj hi hξ
  refine ⟨_,hM.comp hT,fun p a ha hu => ?_⟩
  obtain ⟨b,hb,hu',heq⟩ := h p a ha hu
  obtain ⟨e,I,he,hn,hs,hI,hi,hout⟩ := h' (T p)
  refine ⟨e,I,hn,hs,hI,hi,?_⟩
  rw [Tape.queue_interval (hout b hb hu') he]
  exact heq

end Competing.Spectrum
