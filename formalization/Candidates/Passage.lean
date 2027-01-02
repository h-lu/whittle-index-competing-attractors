module
public import Competing.Passage

/-! Lemma 3.3. The first-entry statement is in Candidates.Hitting. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
namespace Competing.Candidate

def lemma3_3 : Prop :=
  ∃ alg : Program, ∀ (d : ℕ) (A : RationalArm d), A.good →
    ∃ C : ℚ, Prints alg A.code (nameQ C) ∧ stepEstimates A.real C

end Competing.Candidate
