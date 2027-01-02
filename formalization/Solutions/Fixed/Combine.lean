module
public import Solutions.Fixed.Static

/-! Logical assembly for the *same* plant. All three missing estimates
are explicit premises of this intermediate implication. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset
open scoped Classical
namespace Competing
open Memory

open Candidate

namespace Calendar
open Assembly
variable {I : Type} [Fintype I] {S : Spec I}

theorem Plant.Ready.combine {P : Plant S} (hp : P.Ready) (h : Prepared P.model)
    (hl : localStructure P.model) (hf : transferFormula P.model)
    (hg : logBounds P.model P.model.J.closed)
    (hstrict : ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ q ∈ P.model.I.closed, ∀ q' ∈ P.model.I.closed,
      q < q' → c₀ * (q'-q) ≤ P.model.B₀ q - P.model.B₀ q') :
    fixedArm := by
  have ht := h.transfer_of hf hg
  have ha := h.entrances.restrict hl
  have hm := ht.minima hl h.regions h.prices ha
  have hs := ht.spectrum hl h.profile hm
  obtain ⟨hr,hlem⟩ := ht.recovery_all h.prices h.regions h.pulse h.entrances
  have he := ht.exponents hm h.regions hl ha hr.2.2.2.2.2.2.2.1
  obtain ⟨hu,hc⟩ := hm.effective h.data.1 h.regions hl
  obtain ⟨hh,c,hc',hsep⟩ := hp.zone.capacity hp.swap ht hl h.pulse h.entrances
  have hb : barrier P.model := ⟨fun q hq => ⟨hm.equal h.data.1 ha hq,
    lt_of_lt_of_le (lt_add_of_pos_right _ hc') (hsep q hq)⟩,hu,hc,hstrict⟩
  exact ⟨_,P.model,⟨ht,hl,hs,hm⟩,hs.decide,hs.advice,hr,hh,hb,he,
    ht.threshold hr hl hu he,h.profile,Reduction.common hs,hlem⟩

end Calendar
end Competing
