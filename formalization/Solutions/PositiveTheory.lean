module
public import Solutions.PositivePassage
public import Solutions.Corollary3_8
public import Solutions.Lemma3_4

/-! All nine audited results on the positive theory branch. -/
public section
namespace Competing.Solution

theorem proves_positiveTheory : Candidate.positiveTheory :=
  ⟨proves_theorem2_1,proves_lemma2_2,proves_lemma2_3,proves_proposition3_1,proves_lemma3_3,
   proves_lemma3_4,proves_theorem3_6,proves_corollary3_7,proves_corollary3_8⟩

end Competing.Solution
