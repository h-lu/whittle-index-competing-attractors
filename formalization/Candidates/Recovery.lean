module
public import Candidates.Geometry

/-! Unproved recovery clauses. All policies refer to one labelled model and
the same initial law in each comparison. No upper bound on arms moved is added. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter Topology
namespace Competing.Candidate

variable {d : ℕ}

/-- Theorem 7.1(1), exponential worst return and well-defined scale. -/
def returnGrowth (C : Construction d) : Prop :=
  ∃ c M : ℝ, 0 < c ∧ 0 < M ∧ uniformLarge C.J.closed fun b =>
    C.D.hitFinite b C.A₀ ∧ Real.exp (c*b.N) ≤ C.T₀ b ∧ C.T₀ b ≤ Real.exp (M*b.N) ∧
    ∀ ι, 0 < C.scale b ι

/-- Equation (7.2). The size bound precedes the frequency and the start.
At frequency zero the right side is zero, without a division by zero. -/
def frontierLaw (C : Construction d) : Prop :=
  ∀ ε : ℝ, 0 < ε → uniformLarge C.J.closed fun b =>
    ∀ ι, ∀ δ ∈ Set.Icc (0 : ℝ) 1,
      relative ε (C.D.frontier b ι δ) (C.target b ι δ)

def endpoints (C : Construction d) : Prop :=
  ∀ b : Budget, b.alpha ∈ C.J.closed → ∀ ι,
    C.D.frontier b ι 0 = 0 ∧ C.D.frontier b ι 1 = C.D.gap b ι

/-- Theorem 7.1(2), on every visit, without prefix rationing. -/
def triggerLaw (C : Construction d) : Prop :=
  (∃ c : ℝ, 0 < c ∧ uniformLarge C.J.closed fun b =>
    ∀ ι, C.Vstar - C.VB b ι ≤ Real.exp (-c*b.N)) ∧
  ∀ ε : ℝ, 0 < ε → uniformLarge C.J.closed fun b =>
    ∀ ι, relative ε (C.dB b ι) (C.D.gap b ι / C.scale b ι)

/-- Theorem 7.1(3). Deterministic prefix bound on every consistent history.
The asymptotic comparison is on the gain, even for arbitrarily small δ > 0. -/
def prefixLaw (C : Construction d) : Prop :=
  (∀ b : Budget, b.alpha ∈ C.J.closed → ∀ δ ∈ Set.Ioc (0 : ℝ) 1,
    (∀ h : Past d b, follows (C.limited δ) h → dates h ≤ ⌊(h.length : ℝ) * δ⌋₊) ∧
    ∀ ι : Initial d b, C.D.frequency (C.limited δ) ι ≤ δ) ∧
  ∀ ε : ℝ, 0 < ε → uniformLarge C.J.closed fun b =>
    ∀ ι, ∀ δ ∈ Set.Ioc (0 : ℝ) 1,
      relative ε (C.D.upper (C.limited δ) ι - C.D.wValue b ι) (C.target b ι δ)

def recovery (C : Construction d) : Prop :=
  prices C ∧ regions C ∧ pulse C ∧ triggerDates C ∧ returnGrowth C ∧
  frontierLaw C ∧ endpoints C ∧ triggerLaw C ∧ prefixLaw C

/-- Theorem 8.1. A common exponential relative error for three policies'
losses to V. The comparison term is the binomial *mean shortfall per arm*. -/
def hardCost (C : Construction d) : Prop :=
  (∃ c M : ℝ, 0 < c ∧ 0 < M ∧ uniformLarge C.I.closed fun b =>
    ∀ ι, ∀ v ∈ ({C.D.hard b ι, C.permanent b ι, C.VB b ι} : Set ℝ),
      relative (M * Real.exp (-c*b.N)) (C.Vstar-v) (C.cheapest * C.shortage b)) ∧
  ∃ c M : ℝ, 0 < c ∧ 0 < M ∧ uniformLarge C.I.closed fun b =>
    ∀ ι, c * C.capScale b ≤ C.Vstar - C.D.hard b ι ∧
      C.Vstar - C.D.hard b ι ≤ M * C.capScale b

/-- Theorem 8.2(1), on the whole real interval. -/
def barrier (C : Construction d) : Prop :=
  (∀ q ∈ C.I.closed, C.B₀ q = C.B₁ q ∧ C.capRate q < C.B₀ q) ∧
  ContinuousOn C.B₀ C.I.closed ∧ effectiveScalar C.I C.B₀ ∧
  ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ q ∈ C.I.closed, ∀ q' ∈ C.I.closed,
    q < q' → c₀ * (q'-q) ≤ C.B₀ q - C.B₀ q'

/-- Theorem 8.2(2). A single effective N₀ works for both absolute errors. -/
def exponentLaw (C : Construction d) : Prop :=
  ∃ bound : Program, ∀ ε : ℚ, 0 < ε → ∃ N₀ : ℕ,
    Prints bound (nameQ ε) N₀ ∧
    ∀ b : Budget, N₀ ≤ b.N → b.alpha ∈ C.I.closed →
      0 < C.T₀ b ∧ |Real.log (C.T₀ b) / b.N - C.B₀ b.alpha| ≤ ε ∧
      ∀ ι, 0 < C.dB b ι ∧ |-(Real.log (C.dB b ι)) / b.N - C.B₀ b.alpha| ≤ ε

/-- Unnumbered consequence after (8.4). No assertion at equality. -/
def frequencyThreshold (C : Construction d) : Prop :=
  ∀ q ∈ C.I.closed, ∀ B, along B q → (∀ᶠ n in atTop, (B n).alpha ∈ C.I.closed) →
    ∀ (ι : Starts d) (a : ℝ), 0 < a →
      let share := fun n => C.D.frontier (B n) (ι (B n)) (Real.exp (-a*(B n).N)) /
        C.D.gap (B n) (ι (B n))
      (a < C.B₀ q → Tendsto share atTop (𝓝 1)) ∧
      (C.B₀ q < a → Tendsto share atTop (𝓝 0))

end Competing.Candidate
