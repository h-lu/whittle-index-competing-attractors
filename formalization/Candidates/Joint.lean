module
public import Candidates.Bias
public import Candidates.Coding
public import Candidates.Recovery

/-! One existential witness for all fixed-arm claims. All conjuncts, including
construction and algorithmic specifications, are goals. This file inhabits none. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
namespace Competing.Candidate
variable {d : ℕ}

/-- Identifies J, I*, the same transfer data and the two actual minimizing orbits. -/
def constructed (C : Construction d) : Prop :=
  transfer C ∧ localStructure C ∧ spectrum C ∧ twoMinima C

/-- The individual roots are projections of the common construction.
They are not sufficient in isolation to discharge the common-existence goal. -/
def theorem7_1 : Prop :=
  ∃ d, ∃ C : Construction d, constructed C ∧ recovery C

def theorem8_1 : Prop :=
  ∃ d, ∃ C : Construction d, constructed C ∧ recovery C ∧ hardCost C

def theorem8_2 : Prop :=
  ∃ d, ∃ C : Construction d, constructed C ∧ recovery C ∧ barrier C ∧ exponentLaw C

/-- Required shared witness. No quota, computation index, size, initial law,
test accuracy or intervention frequency precedes the arm. -/
def fixedArm : Prop :=
  ∃ d, ∃ C : Construction d,
    constructed C ∧ decisions C ∧ supplemented C ∧ recovery C ∧
    hardCost C ∧ barrier C ∧ exponentLaw C ∧ frequencyThreshold C ∧
    profileLaw C ∧ commonReduction C ∧ recoveryLemmas C

end Competing.Candidate
