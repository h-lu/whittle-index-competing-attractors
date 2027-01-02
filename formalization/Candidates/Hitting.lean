module
public import Candidates.Passage
public import Competing.Control

/-! Lemma 3.4 in the joint import context. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
namespace Competing.Candidate

def lemma3_4 : Prop :=
  ∃ approx modulus bound : Program,
    ∀ (d : ℕ) (A : RationalArm d), A.good → ∀ R : Domain d, R.valid A.real →
      let D := A.real
      let input := rateInput A R
      let Δ : Set (V d) := {x | simplex x}
      ContinuousOn (fun p : ℝ × V d × V d => D.passage p.1 p.2.1 p.2.2)
        (R.set ×ˢ (Δ ×ˢ Δ)) ∧
      effectivePassage input R.set D approx modulus ∧
      (∀ η : ℚ, 0 < η → ∃ (n₀ N₀ : ℕ) (γ δ : ℚ),
        Prints bound (input, nameQ η) (n₀, N₀, nameQ γ, nameQ δ) ∧
        passageBound D R.set η n₀ N₀ γ δ) ∧
      ∀ q ∈ R.set, ∀ x, simplex x →
        IsLeast {v | ∃ E, D.orbit q E ∧ v = D.between q {x} E} 0

end Competing.Candidate
