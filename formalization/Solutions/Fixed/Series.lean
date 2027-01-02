module
public import Solutions.Fixed.Parameters

/-! Compose both searches on a varying precision request. First encode
the whole rational model, then run the subdivision and affine-list
machine on the derived input and replace the provisional inner interval.
No final output is a parameter of the combined program. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
namespace Competing.Calendar.Discovery
open Candidate
variable {d : ℕ} {C : ℕ → Construction d} {p c : Program}

theorem at_zero {s x : ℕ} (h : Prints p s x) : ∃ w, Prints w (0:ℕ) x := by
  -- At the production request the program itself is the certificate.
  by_cases hs : s = 0
  · subst s
    exact ⟨p,h⟩
  have ha : Computable (fun _ : ℕ => x) :=
    printed_total (c := p) (Computable.const s) (fun _ => h)
  obtain ⟨w,hw⟩ := Computable_program ha
  exact ⟨w,hw 0⟩

theorem combine (hp : ∀ s, Prints p s (C s).code)
    {J : ℕ → Segment} {l : ℕ → ℕ}
    (hc : ∀ s, Prints c ((C s).arm.code,(C s).J.code,(C s).L) ((J s).code,l s)) :
    ∃ w : Program, ∀ s, Prints w s ({C s with I := J s} : Construction d).code := by
  have ha : Computable (fun s => (C s).code) := printed_total Computable.id hp
  unfold Construction.code at ha
  have hb := Computable.encode_iff.mp ha
  have hA := Computable.fst.comp hb
  have hJ := Computable.fst.comp (Computable.snd.comp hb)
  have hs := Computable.snd.comp (Computable.snd.comp (Computable.snd.comp hb))
  have hl : Computable (fun s => (C s).L) :=
    Computable.fst.comp (Computable.snd.comp (Computable.snd.comp (Computable.snd.comp
    (Computable.snd.comp (Computable.snd.comp (Computable.snd.comp (Computable.snd.comp
    (Computable.snd.comp hs))))))))
  have hI : Computable (fun s => ((J s).code,l s)) :=
    printed_total (c := c) (hA.pair (hJ.pair hl)) hc
  have hm : Computable (fun s => ({C s with I := J s} : Construction d).code) :=
    Computable.encode.comp (hA.pair (hJ.pair ((Computable.fst.comp hI).pair hs)))
  exact Computable_program hm

theorem inner (hp : ∀ s, Prints p s (C s).code) (h : ∀ s, Prepared (C s)) :
    ∃ w : Program, ∀ s, ∃ I,
      let U := {C s with I := I}
      Prints w s U.code ∧ Prepared U ∧ localStructure U := by
  obtain ⟨c,hc⟩ := Atlas.machine
  choose t ht he using (fun s =>
    hc (C s) (h s).data.1 (h s).data.2.2.1 fun _ hq => ((h s).dynamics.1 _ hq).2.2.2.2.2.1)
  obtain ⟨w,hw⟩ := combine (J := fun s => Atlas.segment (t s))
    (l := fun s => Atlas.rowCode d (t s).1) hp (c := c) he
  refine ⟨w,fun s => ⟨_,hw s,?_,Atlas.sound (h s).data.1 (h s).data.2.2.1 (t s) (ht s) (he s)⟩⟩
  have g := h s
  refine ⟨?_,g.dynamics,g.comparison,g.prices,g.regions,g.pulse,g.entrances⟩
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,_⟩ := g.data
  exact ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,at_zero (hw s)⟩

end Competing.Calendar.Discovery
