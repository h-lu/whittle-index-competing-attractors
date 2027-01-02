module
public import Solutions.Transfer

/-! The spectrum, both completeness problems and the supplementary information use the plant selected before any instance of these problems. -/
@[expose] public section
set_option autoImplicit false
namespace Competing
open Candidate Calendar
namespace Solution

theorem spectrum_at {d : ℕ} {C : Construction d} (h : Prepared C) (hl : localStructure C)
    (ht : transfer C) : constructed C := by
  have hm := ht.minima hl h.regions h.prices (h.entrances.restrict hl)
  exact ⟨ht,hl,ht.spectrum hl h.profile hm,hm⟩

theorem proves_corollary6_1 : Candidate.corollary6_1 := by
  obtain ⟨_,_,_,P,_,h,hl,ht⟩ := realized
  obtain ⟨_,_,hs,hm⟩ := spectrum_at h hl ht
  exact ⟨_,P.model,hs,hs.decide,hm,hs.advice⟩

theorem proves_theorem1_2 : Candidate.theorem1_2 := by
  obtain ⟨d,C,hs,hd,_⟩ := proves_corollary6_1
  exact ⟨d,C,hs,hd⟩

theorem proves_theorem1_1 : Candidate.theorem1_1 := by
  obtain ⟨d,C,hs,_⟩ := proves_theorem1_2
  exact ⟨d,C,hs⟩

end Solution
end Competing
