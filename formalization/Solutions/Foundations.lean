module
public import Solutions.Compilation
public import Candidates
public import Solutions.QueueLaw
public import Solutions.Finite
public import Solutions.Minima
public import Solutions.PositiveEvaluation

@[expose] public section
namespace Competing.Solution

theorem proves_modelChecks : Candidate.modelChecks :=
  ⟨proves_finiteLaw, proves_populationLaw, proves_positiveEvaluation, proves_minimaExist⟩

theorem proves_supporting : Candidate.supporting :=
  ⟨proves_modelChecks, proves_compilation, proves_queueLaw⟩

end Competing.Solution
