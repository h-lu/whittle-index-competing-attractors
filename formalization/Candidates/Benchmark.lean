module
public import Competing.Single

/-! Unproved targets from §2. All are types of future proofs, including the
finite-law checks. None is available as a hypothesis for another target. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter Topology
open scoped Classical
namespace Competing.Candidate

/-- Checks on the use of limUnder, limsup and the normalized Bellman pair. -/
def finiteLaw : Prop :=
  ∀ (d : ℕ) (D : Arm d), D.Stochastic →
    (∀ (b : Budget) (ι : Initial d b),
      Tendsto (D.cesaro wip ι) atTop (𝓝 (D.wValue b ι)) ∧
      (∀ S, Tendsto (D.visitAverage b ι S) atTop (𝓝 (D.μ b ι S))) ∧
      ∀ x : Pop d b, activeCounts x (topK Fin.val x) = wCounts b (counts x) ∧
        ∀ (a : Move b) (m : Counts d),
          (∑ y : Pop d b, if counts y = m then D.step x a y else 0) =
            D.countStep (counts x) (activeCounts x a) m) ∧
    (D.Recurrent → (∀ ν, ∃! gh, D.Bellman ν gh) ∧
      (∀ q ∈ Set.Icc (0 : ℝ) 1, ∃ w, optimum D q w) ∧
      (D.Indexable → ∀ i, IsLeast {ν | D.optimalAction ν i false} (D.index i)))

/-- Theorem 2.1, (2.6). The constant precedes both the budget and the initial law. -/
def rootComparison : Prop :=
  ∀ (d : ℕ) (D : Arm d), D.Standard →
    ∃ C : ℝ, 0 < C ∧ ∀ (b : Budget) (ι : Initial d b),
      0 ≤ D.lossOpt b ι ∧ D.lossOpt b ι ≤ C / Real.sqrt b.N

/-- Theorem 2.1, (2.7). Slacks use the fixed supporting charge at the limit.
The allocation and the Cesàro occupancy use the implemented budget. -/
def slackCriterion : Prop :=
  ∀ (d : ℕ) (D : Arm d), D.Standard →
    ∀ q ∈ Set.Ioo (0 : ℝ) 1, ∀ ν, D.supporting q ν →
    ∀ B : Sizes, along B q → ∀ ι : (n : ℕ) → Initial d (B n),
      (Tendsto (fun n => D.gap (B n) (ι n)) atTop (𝓝 0) ↔
        ∀ ε : ℝ, 0 < ε →
          Tendsto (fun n => D.μ (B n) (ι n) (fun m => ε < D.badMass (B n) ν m))
            atTop (𝓝 0))

def theorem2_1 : Prop := rootComparison ∧ slackCriterion

/-- Lemma 2.2. The two algorithms take the actual encoded arm and budget or charge.
The same deterministic selector works for every start of that problem. -/
def lemma2_2 : Prop :=
  ∃ hardAlg singleAlg : Program, ∀ (d : ℕ) (A : RationalArm d), A.good →
    let D := A.real
    (∀ b : Budget, ∃ (v : ℚ) (f : Pop d b → Move b) (g : Counts d → Counts d),
      Prints hardAlg (A.code, b.N, b.K) (nameQ v) ∧
      (∀ x, activeCounts x (f x) = g (counts x)) ∧
      ∀ ι, D.hard b ι = v ∧
        Tendsto (D.cesaro (fun _ x => PMF.pure (f x)) ι) atTop (𝓝 (v : ℝ))) ∧
    ∀ ν : ℚ, ∃ (v : ℚ) (f : Rule d),
      Prints singleAlg (A.code, nameQ ν) (nameQ v) ∧
      ∀ ι, D.singleOpt ν ι = v ∧
        Tendsto (D.singleAverage ν (fun _ i => PMF.pure (f i)) ι) atTop (𝓝 (v : ℝ))

/-- Lemma 2.3. Finiteness in the last clause concerns only periodic points. -/
def lemma2_3 : Prop :=
  ∀ (d : ℕ) (A : RationalArm d), A.good →
    let D := A.real
    ∃ π : ℝ → V d, (∀ i, piecewiseQA (fun q => π q i)) ∧
      (∀ i a, piecewiseQA (fun q => z q (π q) i a)) ∧
      ∀ q ∈ Set.Ioo (0 : ℝ) 1,
        (∀ x, D.Fixed q x ↔ x = π q) ∧
        (∀ w, optimum D q w ↔ w = z q (π q)) ∧
        ({x | ∃ n, D.period q x n}.Finite →
          ∀ E, D.orbit q E → E ≠ {π q} → 0 < D.orbitLoss q E)

end Competing.Candidate
