module
public import Candidates.Benchmark
public import Competing.Effective

/-! Guard conditions and evaluation lemmas owed by a future proof.
These are separate unproved obligations, never assumptions of a paper target. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter Topology
namespace Competing.Candidate

/-- Actual probabilities, integrability at finite sizes, and validity of ranking. -/
def populationLaw : Prop :=
  ∀ (d : ℕ) (D : Arm d), D.Stochastic → ∀ b : Budget,
    (∀ (x : Pop d b) a, (∀ y, 0 ≤ D.step x a y) ∧ (∑ y, D.step x a y) = 1) ∧
    (∀ (ι : Initial d b) (σ : Policy d b) (t : ℕ),
      D.expect σ ι t (fun _ _ => 1) = 1) ∧
    (∃ M : ℝ, ∀ (ι : Initial d b) (σ : Policy d b) (n : ℕ), |D.cesaro σ ι n| ≤ M) ∧
    ∀ r : State d → ℕ, Function.Injective r →
      (∀ x : Pop d b, activeCounts x (topK r x) = byRank b r (counts x)) ∧
      ∀ ι : Initial d b, Tendsto (D.cesaro (priority r) ι) atTop (𝓝 (D.orderValue r b ι))

/-- Priority rewards, atom probabilities and LP values are computable on positive inputs.
Computing an individual atom does not require encoding an initial law. -/
def positiveEvaluation : Prop :=
  ∃ priorityAlg atomAlg lpAlg : Program, ∀ (d : ℕ) (A : RationalArm d), A.good →
    let D := A.real
    D.Standard ∧
    (∀ q : ℚ, 0 < q → q < 1 → ∃ v : ℚ,
      Prints lpAlg (A.code, nameQ q) (nameQ v) ∧ D.relaxed q = v) ∧
    ∀ b : Budget,
      (∃ v : ℚ, Prints priorityAlg (A.code, b.N, b.K) (nameQ v) ∧ ∀ ι, D.wValue b ι = v) ∧
      ∀ m, ValidCounts b m → ∃ v : ℚ, 0 < v ∧
        Prints atomAlg (A.code, b.N, b.K, List.ofFn m) (nameQ v) ∧ ∀ ι, D.atom b ι m = v

/-- The one-step infimum is a minimum. Tree and rate minima use nonempty
families. No general attainment assertion is made for arbitrary path lengths. -/
def minimaExist : Prop :=
  ∀ (d : ℕ) (A : RationalArm d), A.good → ∀ q ∈ Set.Ioo (0 : ℝ) 1,
    let D := A.real
    (∀ x y, simplex x → simplex y →
      ∃ v : State d → Bool → V d, (∀ i a, simplex (v i a)) ∧
        (∑ i, ∑ a, z q x i a • v i a) = y ∧
        D.oneCost q x y = ∑ i, ∑ a, z q x i a * kl (v i a) (D.row i a)) ∧
    (D.finiteChain q →
      {E | D.orbit q E}.Finite ∧ (∃ E, D.minimizing q E) ∧
      (∀ E, D.orbit q E → 0 ≤ D.tree q E ∧ 0 ≤ D.u q E) ∧
      ∀ y, simplex y → ∃ E, D.orbit q E ∧ D.rate q y = D.u q E + D.between q E {y})

def modelChecks : Prop := finiteLaw ∧ populationLaw ∧ positiveEvaluation ∧ minimaExist

end Competing.Candidate
