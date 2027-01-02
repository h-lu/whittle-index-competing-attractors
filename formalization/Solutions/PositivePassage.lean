module
public import Candidates.Benchmark
public import Candidates.Passage
public import Candidates.Rates

/-! The standalone Positive statement introduces byTime before any waitTo.
Use the same equations and propositions here in that exact import context.
The joint entry point uses Competing.Control and Candidates.Hitting. -/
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

namespace Candidate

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

def positiveTheory : Prop :=
  theorem2_1 ∧ lemma2_2 ∧ lemma2_3 ∧ proposition3_1 ∧ lemma3_3 ∧ lemma3_4 ∧
  theorem3_6 ∧ corollary3_7 ∧ corollary3_8

end Candidate
end Competing
