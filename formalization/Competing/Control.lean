module
public import Competing.Construction
public import Mathlib.Data.Nat.Choose.Basic

/-! Date counts, upper expected frequency, the gain frontier, the two trigger
rules, the original rule's worst mean hitting time and the binomial benchmark. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter Topology
open scoped Classical
namespace Competing

variable {d : ℕ} {b : Budget}

/-- Compare the active vector by state at the *current* observation. -/
def intervention (x : Pop d b) (a : Move b) : Prop :=
  activeCounts x a ≠ wCounts b (counts x)

def dates (h : Past d b) : ℕ :=
  (h.filter fun xa => decide (intervention xa.1 xa.2)).length

/-- Every finite history following the policy, even with arbitrary observations.
Histories are stored newest first. -/
def follows (σ : Policy d b) : Past d b → Prop
  | [] => True
  | (x,a)::h => follows σ h ∧ a ∈ (σ h x).support

def Arm.frequencyAverage (D : Arm d) (σ : Policy d b) (ι : Initial d b) (T : ℕ) : ℝ :=
  (∑ t ∈ Finset.range T, D.expect σ ι t fun h x =>
    ∑ a, if intervention x a then (σ h x a).toReal else 0) / T

def Arm.frequency (D : Arm d) (σ : Policy d b) (ι : Initial d b) : ℝ :=
  limsup (D.frequencyAverage σ ι) atTop

def Arm.frontier (D : Arm d) (b : Budget) (ι : Initial d b) (δ : ℝ) : ℝ :=
  sSup {u | ∃ σ : Policy d b, D.frequency σ ι ≤ δ ∧ u = D.upper σ ι - D.wValue b ι}

/-- Expected min(τ,n) from counts m. Entry at the initial date costs zero.
Only Whittle actions enter this recursion. -/
def Arm.waitTo (D : Arm d) (b : Budget) (S : Set (V d)) : ℕ → Counts d → ℝ
  | 0, _ => 0
  | n+1, m =>
    if proportions b m ∈ S then 0 else
      1 + ∑ y : Draws m (wCounts b m), D.drawWeight y * D.waitTo b S n (destinations y)

def Arm.meanHit (D : Arm d) (b : Budget) (S : Set (V d)) (m : Counts d) : ℝ :=
  ⨆ n : ℕ, D.waitTo b S n m

/-- Finite real suprema are only used asymptotically, where this guard is owed. -/
def Arm.hitFinite (D : Arm d) (b : Budget) (S : Set (V d)) : Prop :=
  (∃ m, ValidCounts b m ∧ proportions b m ∈ S) ∧
  ∃ M : ℝ, ∀ m, ValidCounts b m → ∀ n, D.waitTo b S n m ≤ M

namespace Construction
variable (C : Construction d)

def T₀ (b : Budget) : ℝ :=
  sSup {t | ∃ m, ValidCounts b m ∧ t = C.D.meanHit b C.A₀ m}

def scale (b : Budget) (ι : Initial d b) : ℝ :=
  (C.cycleCost - (C.Vstar - C.D.wValue b ι)) * C.T₀ b

def target (b : Budget) (ι : Initial d b) (δ : ℝ) : ℝ :=
  min (C.D.gap b ι) (δ * C.scale b ι)

def onTrigger (x : Pop d b) : Prop := proportions b (counts x) ∈ C.trigger

def triggered : Policy d b := fun _ x =>
  if C.onTrigger x then PMF.pure (topK C.pulseRank x) else PMF.pure (topK Fin.val x)

/-- The current date is date h.length+1, counting from 1. The allowance is
for the entire prefix, not a sliding window or an expected-value constraint. -/
def limited (δ : ℝ) : Policy d b := fun h x =>
  if C.onTrigger x ∧ dates h + 1 ≤ ⌊((h.length : ℝ) + 1) * δ⌋₊
  then PMF.pure (topK C.pulseRank x) else PMF.pure (topK Fin.val x)

def VB (b : Budget) (ι : Initial d b) : ℝ := C.D.upper C.triggered ι
def dB (b : Budget) (ι : Initial d b) : ℝ := C.D.frequency C.triggered ι

/-- Nat subtraction gives the positive part. The factor 1/N is outside
the binomial expectation. -/
def shortage (b : Budget) : ℝ :=
  (∑ j ∈ Finset.range (b.N+1), ((b.K-j : ℕ) : ℝ) *
    b.N.choose j * C.a^j * (1-C.a)^(b.N-j)) / b.N

def capScale (b : Budget) : ℝ :=
  Real.exp (-(b.N : ℝ)*C.capRate b.alpha) / (b.N * Real.sqrt b.N)

end Construction

-- As in the joint statement, the first-entry recursion follows waitTo
-- in this module. Lean shares the matcher for their common patterns.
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

end Competing
