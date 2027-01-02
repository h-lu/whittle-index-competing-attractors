module
public import Solutions.Fixed.Issue
public import Solutions.Fixed.Combine
public import Solutions.Decrease.Resample
public import Solutions.Decrease.Schedules

/-! Finish the strict real-quota inequality and assemble every shared-witness clause for a single plant. -/
@[expose] public section
set_option autoImplicit false
namespace Competing
open Candidate Calendar
namespace Solution

theorem decreasing {I : Type} [Fintype I] {S : Assembly.Spec I} {P : Plant S}
    {η r : ℝ} (h : P.Pilot η r) (hc : Prepared P.model) (hl : localStructure P.model) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ q ∈ P.model.I.closed, ∀ q' ∈ P.model.I.closed,
      q < q' → c₀ * (q'-q) ≤ P.model.B₀ q - P.model.B₀ q' := by
  have ht := h.transfer hc
  have ha := hc.entrances.restrict hl
  have hm := ht.minima hl hc.regions hc.prices ha
  have hr := (ht.recovery_all hc.prices hc.regions hc.pulse hc.entrances).1
  have he := ht.exponents hm hc.regions hl ha hr.2.2.2.2.2.2.2.1
  have hu := (hm.effective hc.data.1 hc.regions hl).1
  have hp : 0 < Scale.rare P.δ P.ε := h.scene.rates.pos.trans h.scene.rates.sparse
  exact ⟨Scale.rare P.δ P.ε / 24,by positivity,fun _ hq _ hq' hh =>
    Decrease.strict hl he hu (fun _ => h.separation hc) hq hq' hh⟩

theorem proves_fixedArm : Candidate.fixedArm := by
  obtain ⟨_,_,_,P,_,_,h,hc,hl⟩ := Calendar.discovered
  exact h.ready.combine hc hl (h.formula hc) (h.logarithms hc) (decreasing h hc hl)

end Solution
end Competing
