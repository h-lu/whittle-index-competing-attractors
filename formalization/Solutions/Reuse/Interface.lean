/-
Adapted from Haibo Lu, Whittle singular equilibrium (2026), Apache-2.0.
See licenses/Whittle-NOTICE.txt, licenses/Whittle-Apache-2.0.txt and reports/reuse.tsv.
Changes for competing attractors: selected excerpts, imports, namespaces and names.
-/
module
public import Competing.Data
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Calculus.ContDiff.Defs

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace
namespace Competing
variable {d : ℕ} {b : Budget}

def e (i : State d) : V d := EuclideanSpace.single i 1
def atCut (q : ℝ) (p : V d) (j : State d) : Prop := (∑ i ∈ Finset.Iic j, p i) = q
def Regular (q : ℝ) (p : V d) : Prop := ¬ ∃ j, atCut q p j
def linear (S : Mat d) : V d →ₗ[ℝ] V d := Matrix.toEuclideanLin S
abbrev CountLaw (d : ℕ) := PMF (Counts d)
namespace Arm
variable (D : Arm d)
/-- Fixed-point equation for the actual finite Markov chain on counts. The support
restriction leaves a finite sum, even if there is more than one closed class. -/
def Invariant (b : Budget) (rank : State d → ℕ) (π : CountLaw d) : Prop :=
  (∀ m ∈ π.support, ValidCounts b m) ∧
  ∀ m', (π m').toReal = ∑' m, (π m).toReal * D.countStep m (byRank b rank m) m'

def StationaryOccupation (b : Budget) (law : PMF (Counts d × Counts d)) : Prop :=
  (∀ z ∈ law.support, Feasible b z.1 z.2) ∧
  ∀ m', ∑' l, (law (m',l)).toReal =
    ∑' z, (law z).toReal * D.countStep z.1 z.2 m'
end Arm
namespace Arm
variable (D : Arm d)
def optimalRule (ν : ℝ) (f : Rule d) : Prop :=
  ∃ z, D.Bellman ν z ∧ ∀ i, z.1 + z.2 i = D.charged ν z.2 i (f i)
end Arm

namespace Support
def countReward (D : Arm d) (b : Budget) (m l : Counts d) : ℝ :=
  (∑ i, ∑ a, (groupSize m l i a : ℝ) * D.r a i) / b.N
def Respects (rank : State d → ℕ) (π : Policy d b) : Prop :=
  ∀ h x, ∀ a ∈ (π h x).support, ∀ i ∈ a.val, ∀ j, j ∉ a.val → rank (x i) ≤ rank (x j)
def deterministic (f : Pop d b → Move b) : Policy d b := fun _ x => PMF.pure (f x)

/-- The hard supremum is genuinely attained. Counts suffice despite label-based
history randomization. A single finite stationary rule works from all starts. -/
def FiniteMDPGoal : Prop :=
  ∀ (d : ℕ) (D : Arm d), D.Stochastic → ∀ b : Budget,
    ∃ (f : Pop d b → Move b) (g : Counts d → Counts d),
      (∀ x, activeCounts x (f x) = g (counts x)) ∧
      ∀ ι : Initial d b,
        Tendsto (D.cesaro (deterministic f) ι) atTop (𝓝 (D.hard b ι)) ∧
        (∀ π, D.lower π ι ≤ D.upper π ι ∧ D.upper π ι ≤ D.hard b ι) ∧
        ∃ law, D.StationaryOccupation b law ∧
          D.hard b ι = ∫ z, countReward D b z.1 z.2 ∂law.toMeasure
/-- Expected occupation mass through epoch n-1, with no assumption about
the convergence of the policy or of its sample-path averages. -/
def countEmpirical (D : Arm d) (π : Policy d b) (ι : Initial d b) (n : ℕ)
    (z : Counts d × Counts d) : ℝ :=
  (∑ k ∈ Finset.range n, D.expect π ι k fun h x =>
    ∑ a, if (counts x, activeCounts x a) = z then (π h x a).toReal else 0) / n

def CountLimitsGoal : Prop :=
  ∀ (d : ℕ) (D : Arm d), D.Stochastic → ∀ (b : Budget) (π : Policy d b) (ι : Initial d b),
    let converges := fun (k : ℕ → ℕ) (ρ : PMF (Counts d × Counts d)) =>
      ∀ z, Tendsto (fun n => countEmpirical D π ι (k n) z) atTop (𝓝 (ρ z).toReal)
    (∀ k, StrictMono k → ∀ ρ, converges k ρ →
      D.StationaryOccupation b ρ ∧ Tendsto (D.cesaro π ι ∘ k) atTop
        (𝓝 (∫ z, countReward D b z.1 z.2 ∂ρ.toMeasure))) ∧
    ∀ r ∈ ({D.lower π ι, D.upper π ι} : Set ℝ), ∃ k ρ, StrictMono k ∧ converges k ρ ∧
      D.StationaryOccupation b ρ ∧ (∫ z, countReward D b z.1 z.2 ∂ρ.toMeasure) = r
abbrev OneRule (d : ℕ) := State d → PMF Bool
def ruleEquation (D : Arm d) (ν : ℝ) (f : Rule d) (z : ℝ × V d) : Prop :=
  (∀ i : State d, i.val = 0 → z.2 i = 0) ∧
  ∀ i, z.1 + z.2 i = D.charged ν z.2 i (f i)
def Implements (z : Occupation d) (σ : OneRule d) : Prop :=
  ∀ i a, z i a = (∑ c, z i c) * (σ i a).toReal
def empirical (D : Arm d) (π : Policy d b) (ι : Initial d b) (n : ℕ) : Occupation d :=
  fun i a => (∑ k ∈ Finset.range n, D.expect π ι k fun h x =>
    ∑ u, (π h x u).toReal * (groupSize (counts x) (activeCounts x u) i a : ℝ) / b.N) / n

def OccupationLimitGoal : Prop := ∀ (d : ℕ) (D : Arm d), D.Stochastic →
  ∀ (b : Budget) (π : Policy d b) (ι : Initial d b),
    (∀ n, D.cesaro π ι n = D.payoffLP (empirical D π ι n)) ∧
    (∀ k : ℕ → ℕ, StrictMono k → ∀ z,
      Tendsto (fun j => empirical D π ι (k j)) atTop (𝓝 z) → D.feasibleLP b.alpha z) ∧
    ∃ z, D.feasibleLP b.alpha z ∧ D.payoffLP z = D.upper π ι
def dualPrice (D : Arm d) (q : ℝ) (p : V d) (ν : ℝ) : Prop :=
  (∃ i, 0 < Arm.allocation q p i ∧ Arm.allocation q p i < p i ∧ ν = D.index i) ∨
  ∃ j l, atCut q p j ∧ l.val = j.val + 1 ∧ ν ∈ Set.Icc (D.index l) (D.index j)

end Support
end Competing
