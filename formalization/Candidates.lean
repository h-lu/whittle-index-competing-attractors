module
public import Candidates.Joint
public import Candidates.Passage
public import Candidates.Rates
public import Candidates.WellFormed

/-! Frozen proposition types. There is no theorem asserting any of them. -/
@[expose] public section
set_option autoImplicit false
namespace Competing.Candidate

def positiveTheory : Prop :=
  theorem2_1 ∧ lemma2_2 ∧ lemma2_3 ∧ proposition3_1 ∧ lemma3_3 ∧ lemma3_4 ∧
  theorem3_6 ∧ corollary3_7 ∧ corollary3_8

def principal : Prop := positiveTheory ∧ fixedArm

/-- Model and coding checks are additional obligations for proof development. -/
def supporting : Prop := modelChecks ∧ compilation ∧ queueLaw

end Competing.Candidate
