module
public import Competing.Effective

/-! Probability of first positive entry, and the interfaces of the two
algorithms in Appendix A. The source state can also be the destination. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
namespace Competing
variable {d : ℕ}

def Arm.byTime (D : Arm d) (b : Budget) (y : Counts d) : ℕ → Counts d → ℝ
  | 0, _ => 0
  | n+1, x =>
    ∑ w : Draws x (wCounts b x), D.drawWeight w *
      if destinations w = y then 1 else D.byTime b y n (destinations w)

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

/-- The constants work for every grid pair, even off the supplied quota band.
The anchored estimate uses any designated site and any suitable representative. -/
def passageBound (D : Arm d) (S : Set ℝ) (η : ℚ) (n₀ N₀ : ℕ) (γ δ : ℚ) : Prop :=
  0 < γ ∧ 0 < δ ∧ ∀ q ∈ S, ∀ b : Budget, N₀ ≤ b.N →
    (|b.alpha-q| < δ → ∀ x y, ValidCounts b x → ValidCounts b y →
      let H := ⌊Real.exp ((γ : ℝ) * b.N)⌋₊
      let cost := D.passage q (proportions b x) (proportions b y)
      Real.exp (-(b.N : ℝ)*(cost+η)) ≤ D.byTime b y n₀ x ∧
      D.byTime b y n₀ x ≤ D.byTime b y H x ∧
      D.byTime b y H x ≤ Real.exp (-(b.N : ℝ)*(cost-η))) ∧
    ∀ E, D.orbit q E → ∀ z ∈ E, ∀ y, ValidCounts b y →
      tv (proportions b y) z ≤ d / (b.N : ℝ) →
      ∀ x, simplex x → |D.passage q x (proportions b y) - D.between q {x} E| ≤ η

end Competing
