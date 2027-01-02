module
public import Solutions.Fixed.Issue
public import Solutions.Balance.Transfer
public import Solutions.Fixed.Combine

/-! A constructed plant now satisfies the full transfer law on its own quota interval. -/
@[expose] public section
set_option autoImplicit false
namespace Competing
open Candidate Calendar
namespace Solution

theorem realized : ∃ (I : Type) (_ : Fintype I) (S : Assembly.Spec I) (P : Plant S),
    P.Ready ∧ Prepared P.model ∧ localStructure P.model ∧ transfer P.model := by
  obtain ⟨I,i,S,P,η,r,h,hc,hl⟩ := Calendar.discovered
  exact ⟨I,i,S,P,h.ready,hc,hl,h.transfer hc⟩

theorem proves_proposition4_3 : Candidate.proposition4_3 := by
  obtain ⟨_,_,_,P,_,_,hl,ht⟩ := realized
  exact ⟨_,P.model,ht,hl⟩

theorem proves_theorem4_2 : Candidate.theorem4_2 := by
  obtain ⟨d,C,ht,_⟩ := proves_proposition4_3
  exact ⟨d,C,ht⟩

end Solution
end Competing
