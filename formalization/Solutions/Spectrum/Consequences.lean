module
public import Solutions.Spectrum.Permanent
public import Solutions.Reduction.Decisions
public import Candidates

/-! Assembly for a single witness. None of the existence claims is used
as a lemma in this assembly. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
namespace Competing.Candidate
variable {d : ℕ} {C : Construction d}

theorem twoMinima.range (hm : twoMinima C) : rangeMinima C := by
  intro q hq
  exact ⟨(hm q hq).1,C.π,C.H q,(hm q hq).2⟩

theorem transfer.spectrum (h : transfer C) (hl : localStructure C)
    (hp : profileLaw C) (hm : twoMinima C) : Candidate.spectrum C :=
  ⟨h.1.1,h.1.2.1,hl.1,hm.range,
    Spectrum.each h.2.2.2.1 hp hl,
    Spectrum.exact_family h.2.2.2.1 hp hl h.1.2.2.1,
    Spectrum.effective h.2.2.2.1 hp hl h.1.2.2.1,h.permanent hl⟩

theorem transfer.constructed (h : transfer C) (hl : localStructure C)
    (hp : profileLaw C) (hm : twoMinima C) : Candidate.constructed C :=
  ⟨h,hl,h.spectrum hl hp hm,hm⟩

end Competing.Candidate
