module
public import Competing.Effective

/-! Probability of first positive entry, and the interfaces of the two
algorithms in Appendix A. The source state can also be the destination. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
namespace Competing
variable {d : ℕ}

-- The identical first-entry equations have two canonical elaborations.
-- Joint shares waitTo's matcher in Competing.Control. Positive introduces
-- byTime first in Solutions.PositivePassage. Only the common estimates
-- and approximation interface are needed below the two endpoints.

attribute [local instance] Competing.tv._proof_1 in
def stepEstimates (D : Arm d) (C : ℚ) : Prop :=
  0 < C ∧
  (∀ q ∈ Set.Ioo (0 : ℝ) 1, ∀ x y, simplex x → simplex y →
    2 * tv y (D.fluid q x) ^ 2 ≤ D.oneCost q x y ∧ D.oneCost q x (D.fluid q x) = 0 ∧
    ∀ q' ∈ Set.Ioo (0 : ℝ) 1, ∀ x' y', simplex x' → simplex y' →
      |D.oneCost q x y - D.oneCost q' x' y'| ≤
        (C : ℝ) * Real.sqrt (|q-q'| + tv x x' + tv y y')) ∧
  ∀ b : Budget, ∀ x y, ValidCounts b x → ValidCounts b y →
    let p := D.countStep x (wCounts b x) y
    0 < p ∧ |-(Real.log p) / b.N - D.oneCost b.alpha (proportions b x) (proportions b y)| ≤
      (C : ℝ) * Real.log (b.N + 1) / b.N

def effectivePassage (input : ℕ) (S : Set ℝ) (D : Arm d) (approx modulus : Program) : Prop :=
  (∀ (q : ℚ) (x y : QVec d) (η : ℚ), (q : ℝ) ∈ S →
    simplex (realVec x) → simplex (realVec y) → 0 < η →
    ∃ v : ℚ, Prints approx (input, nameQ q, vecCode x, vecCode y, nameQ η) (nameQ v) ∧
      |(v : ℝ) - D.passage q (realVec x) (realVec y)| ≤ η) ∧
  ∀ η : ℚ, 0 < η → ∃ δ : ℚ, 0 < δ ∧ Prints modulus (input, nameQ η) (nameQ δ) ∧
    ∀ q ∈ S, ∀ q' ∈ S, ∀ x y x' y', simplex x → simplex y → simplex x' → simplex y' →
      |q-q'| + tv x x' + tv y y' < δ → |D.passage q x y - D.passage q' x' y'| ≤ η

end Competing
