module
public import Solutions.Spectrum
public import Solutions.SameArm

/-! Consequences on the same constructed plant. The barrier comparison below separates the two effective exponent estimates from strict decrease on the real interval. -/
@[expose] public section
set_option autoImplicit false
namespace Competing
open Candidate Calendar
namespace Solution

theorem capacity_at {I : Type} [Fintype I] {S : Assembly.Spec I} {P : Plant S}
    (hp : P.Ready) (h : Prepared P.model) (hl : localStructure P.model)
    (ht : transfer P.model) :
    constructed P.model ∧ recovery P.model ∧ hardCost P.model ∧
      recoveryLemmas P.model ∧ exponentLaw P.model ∧ frequencyThreshold P.model ∧
      (∀ q ∈ P.model.I.closed, P.model.B₀ q = P.model.B₁ q ∧ P.model.capRate q < P.model.B₀ q) ∧
      ContinuousOn P.model.B₀ P.model.I.closed ∧ effectiveScalar P.model.I P.model.B₀ := by
  have hs := spectrum_at h hl ht
  have hm := hs.2.2.2
  have ha := h.entrances.restrict hl
  obtain ⟨hr,hlem⟩ := ht.recovery_all h.prices h.regions h.pulse h.entrances
  have he := ht.exponents hm h.regions hl ha hr.2.2.2.2.2.2.2.1
  obtain ⟨hu,hc⟩ := hm.effective h.data.1 h.regions hl
  obtain ⟨hh,c,hc',hsep⟩ := hp.zone.capacity hp.swap ht hl h.pulse h.entrances
  exact ⟨hs,hr,hh,hlem,he,ht.threshold hr hl hu he,fun q hq =>
    ⟨hm.equal h.data.1 ha hq,lt_of_lt_of_le (lt_add_of_pos_right _ hc') (hsep q hq)⟩,hu,hc⟩

theorem proves_theorem8_1 : Candidate.theorem8_1 := by
  obtain ⟨_,_,_,P,hp,h,hl,ht⟩ := realized
  obtain ⟨hs,hr,hh,_⟩ := capacity_at hp h hl ht
  exact ⟨_,P.model,hs,hr,hh⟩

theorem proves_theorem7_1 : Candidate.theorem7_1 := by
  obtain ⟨d,C,hs,hr,_⟩ := proves_theorem8_1
  exact ⟨d,C,hs,hr⟩

theorem proves_theorem8_2 : Candidate.theorem8_2 := by
  obtain ⟨d,C,hc,_,_,hr,_,hb,he,_⟩ := proves_fixedArm
  exact ⟨d,C,hc,hr,hb,he⟩

end Solution
end Competing
