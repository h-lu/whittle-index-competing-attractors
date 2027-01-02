module
public import Competing.Data

/-! Deterministic trajectories, periodic orbits and the actual Cesàro count law. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter Topology
open scoped Classical
namespace Competing

variable {d : ℕ}
abbrev Orbit (d : ℕ) := Finset (V d)

def Arm.chain (D : Arm d) (q : ℝ) (x : V d) : Prop :=
  simplex x ∧ ∀ ε : ℝ, 0 < ε →
    ∃ (n : ℕ) (p : ℕ → V d), 0 < n ∧ p 0 = x ∧ p n = x ∧
      ∀ k < n, simplex (p k) ∧ tv (p (k+1)) (D.fluid q (p k)) ≤ ε

def Arm.finiteChain (D : Arm d) (q : ℝ) : Prop := {x | D.chain q x}.Finite

def Arm.period (D : Arm d) (q : ℝ) (x : V d) (n : ℕ) : Prop :=
  simplex x ∧ 0 < n ∧ (D.fluid q)^[n] x = x ∧
  ∀ m : ℕ, 0 < m → m < n → (D.fluid q)^[m] x ≠ x

def Arm.sites (D : Arm d) (q : ℝ) (x : V d) (n : ℕ) : Orbit d :=
  (Finset.range n).image (fun k => (D.fluid q)^[k] x)

def Arm.orbit (D : Arm d) (q : ℝ) (E : Orbit d) : Prop :=
  ∃ x n, D.period q x n ∧ E = D.sites q x n

def Arm.approachesCycle (D : Arm d) (q : ℝ) : Prop :=
  ∀ x, simplex x → ∃ y n, D.period q y n ∧
    Tendsto (fun k => tv ((D.fluid q)^[k] x) ((D.fluid q)^[k] y)) atTop (𝓝 0)

def Arm.orbitLoss (D : Arm d) (q : ℝ) (E : Orbit d) : ℝ :=
  D.relaxed q - (∑ x ∈ E, D.priorityReward q x) / E.card

def Arm.attracting (D : Arm d) (q : ℝ) (E : Orbit d) : Prop :=
  D.orbit q E ∧ ∃ r : ℝ, 0 < r ∧ ∀ y ∈ E, ∀ x, simplex x → tv x y < r →
    Tendsto (fun k => tv ((D.fluid q)^[k] x) ((D.fluid q)^[k] y)) atTop (𝓝 0)

/-- Probability of a count event averaged over dates 0,...,T-1. -/
def Arm.visitAverage (D : Arm d) (b : Budget) (ι : Initial d b)
    (S : Counts d → Prop) (T : ℕ) : ℝ :=
  (∑ t ∈ Finset.range T, D.expect wip ι t fun _ x => if S (counts x) then 1 else 0) / T

/-- The Cesàro limit for *this* initial law. Its existence is a separate target. -/
def Arm.μ (D : Arm d) (b : Budget) (ι : Initial d b) (S : Counts d → Prop) : ℝ :=
  limUnder atTop (D.visitAverage b ι S)

def Arm.atom (D : Arm d) (b : Budget) (ι : Initial d b) (m : Counts d) : ℝ :=
  D.μ b ι (· = m)

def Arm.badMass (D : Arm d) (b : Budget) (ν : ℝ) (m : Counts d) : ℝ :=
  ∑ i, ∑ a, if 0 < D.slack ν i a then z b.alpha (proportions b m) i a else 0

/-- There is a fixed phase, even if the trajectory is not eventually periodic. -/
def Arm.phaseConclusion (D : Arm d) (q : ℝ) : Prop :=
  (∀ x, D.chain q x ↔ ∃ n, D.period q x n) ∧ D.approachesCycle q

/-- A full rational affine graph on a quota interval, indexed by Fin k.
The permutation acts on the sites, not on the orbits. -/
structure AffineList (d k : ℕ) where
  base : Fin k → QVec d
  slope : Fin k → QVec d
  perm : Equiv.Perm (Fin k)

variable {k : ℕ}

def AffineList.site (L : AffineList d k) (q : ℝ) (j : Fin k) : V d :=
  realVec (L.base j) + q • realVec (L.slope j)

def AffineList.code (L : AffineList d k) : ℕ :=
  Encodable.encode (List.ofFn fun j =>
    (vecCode (L.base j), vecCode (L.slope j), (L.perm j).val))

def AffineList.complete (L : AffineList d k) (D : Arm d) (I : Segment) : Prop :=
  ∀ q ∈ I.closed, Function.Injective (L.site q) ∧
    (∀ x, D.chain q x ↔ ∃ j, L.site q j = x) ∧
    ∀ j, D.fluid q (L.site q j) = L.site q (L.perm j)

/-- Rational singleton (no list needed), or the supplied-list interval of §3.3. -/
inductive Domain (d : ℕ)
  | point (q : ℚ)
  | band (I : Segment) {k : ℕ} (L : AffineList d k)

def Domain.set : Domain d → Set ℝ
  | .point q => {(q : ℝ)}
  | .band I _ => I.closed

def Domain.valid (D : Arm d) : Domain d → Prop
  | .point q => 0 < q ∧ q < 1 ∧ D.finiteChain q
  | .band I L => 0 < I.left ∧ I.left ≤ I.right ∧ I.right < 1 ∧ L.complete D I

def Domain.code : Domain d → ℕ
  | .point q => Nat.pair 0 (Encodable.encode (nameQ q))
  | .band I L => Nat.pair 1 (Encodable.encode (I.code, L.code))

def inDomain (D : Arm d) (q : ℝ) : Prop :=
  ∃ R : Domain d, R.valid D ∧ q ∈ R.set

end Competing
