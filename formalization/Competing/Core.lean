/-
Adapted from Haibo Lu, Whittle singular equilibrium, Apache-2.0, © 2026.
See NOTICE and licenses/Whittle-Apache-2.0.txt. Selected finite-model definitions
from Arm, Population and Counts. Trimmed imports and unrelated material, renamed
the namespace and gain to gap, updated comments for this paper.
-/
module
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Order.LiminfLimsup

/-! A labelled population, with states numbered in Whittle order. The propositions
below must be imposed or proved at their actual uses. In particular, a bare Arm
carries no stochasticity, optimality or indexability witness. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter

namespace Competing
/-- State 0 is paper state 1. Increasing labels fix the order even for ties. -/
abbrev State (d : ℕ) := Fin d
abbrev V (d : ℕ) := EuclideanSpace ℝ (State d)
abbrev Mat (d : ℕ) := Matrix (State d) (State d) ℝ

variable {d : ℕ}

def vec (x : State d → ℝ) : V d := WithLp.toLp (↑(2 : ℕ)) x
def dot (x y : V d) : ℝ := ∑ i, x i * y i
def mass (x : V d) : ℝ := ∑ i, x i
def simplex (x : V d) : Prop := (∀ i, 0 ≤ x i) ∧ mass x = 1

/-- false is passive. Each example must establish stochasticity and recurrence. -/
structure Arm (d : ℕ) where
  P : Bool → Mat d
  r : Bool → State d → ℝ

abbrev Rule (d : ℕ) := State d → Bool
def bit (a : Bool) : ℝ := if a then 1 else 0

namespace Arm
variable (D : Arm d)

def row (i : State d) (a : Bool) : V d := vec (D.P a i)
def transition (f : Rule d) : Mat d := Matrix.of fun i k => D.P (f i) i k
def Stochastic : Prop := 0 < d ∧ ∀ i a, simplex (D.row i a)

/-- Primitivity for each of the 2^d single-arm rules. No population-chain assumption. -/
def Recurrent : Prop := ∀ f, ∃ n : ℕ, 0 < n ∧ ∀ i k, 0 < (D.transition f ^ n) i k

def charged (ν : ℝ) (h : V d) (i : State d) (a : Bool) : ℝ :=
  D.r a i - ν * bit a + dot (D.row i a) h

/-- Equation (2.3), with the bias normalized at paper state 1. -/
def Bellman (ν : ℝ) (z : ℝ × V d) : Prop :=
  (∀ i : State d, i.val = 0 → z.2 i = 0) ∧
  ∀ i, z.1 + z.2 i = max (D.charged ν z.2 i false) (D.charged ν z.2 i true)

def optimalAction (ν : ℝ) (i : State d) (a : Bool) : Prop :=
  ∃ z, D.Bellman ν z ∧ z.1 + z.2 i = D.charged ν z.2 i a

/-- Ordinary indexability allows a further active tie after entry into the passive set. -/
def Indexable : Prop := ∀ ν ν' : ℝ, ν < ν' → ∀ i,
  D.optimalAction ν i false → D.optimalAction ν' i false

def index (i : State d) : ℝ := sInf {ν | D.optimalAction ν i false}
def Standard : Prop := D.Stochastic ∧ D.Recurrent ∧ D.Indexable ∧ Antitone D.index

/-- The normalized pair, used only where existence and uniqueness are owed. -/
def gh (ν : ℝ) : ℝ × V d := Classical.epsilon (D.Bellman ν)
def slack (ν : ℝ) (i : State d) (a : Bool) : ℝ :=
  (D.gh ν).1 + (D.gh ν).2 i - D.charged ν (D.gh ν).2 i a

/-- Equation (2.4) permits randomized actions in every state. -/
def feasibleLP (α : ℝ) (z : State d → Bool → ℝ) : Prop :=
  (∀ i a, 0 ≤ z i a) ∧ (∀ k, ∑ a, z k a = ∑ i, ∑ a, z i a * D.P a i k) ∧
  (∑ i, ∑ a, z i a) = 1 ∧ (∑ i, z i true) = α

def payoffLP (z : State d → Bool → ℝ) : ℝ := ∑ i, ∑ a, z i a * D.r a i
def relaxed (α : ℝ) : ℝ := sSup (D.payoffLP '' {z | D.feasibleLP α z})

def allocation (α : ℝ) (m : V d) (i : State d) : ℝ :=
  min (m i) (max (α - ∑ k ∈ Finset.Iio i, m k) 0)

/-- Equation (2.1), the conditional mean, with arbitrary implemented fraction. -/
def fluid (α : ℝ) (m : V d) : V d :=
  ∑ i, ((m i - allocation α m i) • D.row i false + allocation α m i • D.row i true)

def priorityReward (α : ℝ) (m : V d) : ℝ :=
  ∑ i, ((m i - allocation α m i) * D.r false i + allocation α m i * D.r true i)

def Fixed (q : ℝ) (p : V d) : Prop :=
  0 < q ∧ q < 1 ∧ simplex p ∧ D.fluid q p = p

end Arm
/-- An integer quota strictly between zero and the population size. -/
structure Budget where
  N : ℕ
  K : ℕ
  pos : 0 < K
  lt : K < N

namespace Budget
variable (b : Budget)
def alpha : ℝ := (b.K : ℝ) / b.N
end Budget

abbrev Pop (d : ℕ) (b : Budget) := Fin b.N → State d
abbrev Move (b : Budget) := {a : Finset (Fin b.N) // a.card = b.K}
abbrev Past (d : ℕ) (b : Budget) := List (Pop d b × Move b)
abbrev Initial (d : ℕ) (b : Budget) := PMF (Pop d b)

/-- A randomized choice among K-subsets, given every past state and move
(newest first) and the current labeled population. -/
abbrev Policy (d : ℕ) (b : Budget) := Past d b → Pop d b → PMF (Move b)

variable {b : Budget}

def act (a : Move b) (l : Fin b.N) : Bool := decide (l ∈ a.val)

/-- Take the first K labels by rank, resolving within-state ties deterministically. -/
def topK (rank : State d → ℕ) (x : Pop d b) : Move b :=
  let order := (List.finRange b.N).mergeSort (fun l r => decide (rank (x l) ≤ rank (x r)))
  ⟨(order.take b.K).toFinset, by
    have h : order.Nodup := (List.nodup_finRange _).mergeSort
    rw [List.toFinset_card_of_nodup (h.sublist (List.take_sublist ..)), List.length_take]
    simp [order, Nat.min_eq_left b.lt.le]⟩

def priority (rank : State d → ℕ) : Policy d b := fun _ x => PMF.pure (topK rank x)
def wip : Policy d b := priority Fin.val

namespace Arm
variable (D : Arm d)

/-- Given the full past and this allocation, all labeled destinations are drawn
simultaneously and independently. Their rows may differ. -/
def step (x : Pop d b) (a : Move b) (y : Pop d b) : ℝ :=
  ∏ l, D.P (act a l) (x l) (y l)

def reward (x : Pop d b) (a : Move b) : ℝ :=
  (∑ l, D.r (act a l) (x l)) / b.N

/-- Finite-dimensional laws as expectations of arbitrary cylinder tests.
The test receives all completed state-action pairs and the final observation. -/
def run (π : Policy d b) (test : Past d b → Pop d b → ℝ) :
    ℕ → Past d b → Pop d b → ℝ
  | 0, h, x => test h x
  | n+1, h, x => ∑ a : Move b, (π h x a).toReal *
      ∑ y : Pop d b, D.step x a y * run π test n ((x,a) :: h) y

def expect (π : Policy d b) (ι : Initial d b) (n : ℕ)
    (test : Past d b → Pop d b → ℝ) : ℝ :=
  ∑ x, (ι x).toReal * D.run π test n [] x

def meanReward (π : Policy d b) (ι : Initial d b) (n : ℕ) : ℝ :=
  D.expect π ι n fun h x => ∑ a, (π h x a).toReal * D.reward x a

def cesaro (π : Policy d b) (ι : Initial d b) (n : ℕ) : ℝ :=
  (∑ k ∈ Finset.range n, D.meanReward π ι k) / n

def upper (π : Policy d b) (ι : Initial d b) : ℝ := limsup (D.cesaro π ι) atTop
def lower (π : Policy d b) (ι : Initial d b) : ℝ := liminf (D.cesaro π ι) atTop

/-- All causal policies enter the supremum, including those without a limit.
Stationary attainment is a separate obligation. -/
def hard (b : Budget) (ι : Initial d b) : ℝ := ⨆ π : Policy d b, D.upper π ι
def wValue (b : Budget) (ι : Initial d b) : ℝ := D.upper wip ι
def lossW (b : Budget) (ι : Initial d b) : ℝ := D.relaxed b.alpha - D.wValue b ι
def lossOpt (b : Budget) (ι : Initial d b) : ℝ := D.relaxed b.alpha - D.hard b ι
def gap (b : Budget) (ι : Initial d b) : ℝ := D.hard b ι - D.wValue b ι

def orderValue (rank : State d → ℕ) (b : Budget) (ι : Initial d b) : ℝ :=
  D.upper (priority rank) ι
end Arm
abbrev Counts (d : ℕ) := State d → ℕ

def counts (x : Pop d b) : Counts d := fun i => (Finset.univ.filter (x · = i)).card
def activeCounts (x : Pop d b) (a : Move b) : Counts d :=
  fun i => (a.val.filter (x · = i)).card
def proportions (b : Budget) (m : Counts d) : V d := vec fun i => (m i : ℝ) / b.N
def ValidCounts (b : Budget) (m : Counts d) : Prop := ∑ i, m i = b.N
def Feasible (b : Budget) (m l : Counts d) : Prop :=
  ValidCounts b m ∧ (∀ i, l i ≤ m i) ∧ (∑ i, l i) = b.K

def byRank (b : Budget) (rank : State d → ℕ) (m : Counts d) : Counts d :=
  fun i => min (m i) (b.K - ∑ k ∈ Finset.univ.filter (fun k => rank k < rank i), m k)
def wCounts (b : Budget) (m : Counts d) : Counts d := byRank b Fin.val m

/-- Separate independent categorical trials for each state and action.
Aggregating the destinations gives a convolution of multinomial counts. -/
def groupSize (m l : Counts d) (i : State d) (a : Bool) : ℕ :=
  if a then l i else m i - l i
abbrev Draws (m l : Counts d) :=
  (i : State d) → (a : Bool) → Fin (groupSize m l i a) → State d
def destinations {m l : Counts d} (y : Draws m l) : Counts d := fun k =>
  ∑ i, ∑ a, (Finset.univ.filter (fun r => y i a r = k)).card

namespace Arm
variable (D : Arm d)
def drawWeight {m l : Counts d} (y : Draws m l) : ℝ :=
  ∏ i, ∏ a, ∏ r, D.P a i (y i a r)
def countStep (m l m' : Counts d) : ℝ :=
  ∑ y : Draws m l, if destinations y = m' then D.drawWeight y else 0

end Arm
end Competing
