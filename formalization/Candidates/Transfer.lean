module
public import Competing.Profile

/-! Unproved Theorem 4.2 and Proposition 4.3. Open clauses take the same
finite construction as argument. The assembled goals existentially bind it. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter Topology
namespace Competing.Candidate

variable {d : ℕ}
attribute [local instance] Competing.Construction.ξ._proof_1 Competing.Construction.ξ._proof_2 in
def transferData (C : Construction d) : Prop :=
  C.arm.good ∧ C.D.bounded ∧ C.J.nontrivial ∧ 0 < C.L ∧ C.sigma.PosDef ∧
  StrictMonoOn C.ξ C.J.closed ∧ Set.BijOn C.ξ C.J.closed (Set.Icc (3/5) (4/5)) ∧
  ∃ producer : Program, Prints producer (0 : ℕ) C.code

def transferDynamics (C : Construction d) : Prop :=
  (∀ q ∈ C.J.closed,
    (∀ w, optimum C.D q w ↔ w = z q C.π) ∧ C.D.relaxed q = C.Vstar ∧
    (∀ x, C.D.Fixed q x ↔ x = C.π) ∧ (∃! i, splitAt q C.π i) ∧
    (∃ x, C.D.period q x C.L ∧ C.D.sites q x C.L ≠ {C.π} ∧
      C.D.attracting q (C.D.sites q x C.L)) ∧
    C.D.finiteChain q ∧
    (∀ x, C.D.chain q x ↔ simplex x ∧ (C.D.fluid q)^[C.L] x = x) ∧
    C.D.approachesCycle q) ∧
  (∃ (t : ℕ) (r : ℝ), 0 < t ∧ 0 < r ∧
    (∀ q ∈ C.J.closed, ∀ x ∈ ball C.π r, (C.D.fluid q)^[t] x = C.π) ∧
    ∀ b b' : Budget, b.N = b'.N → b.alpha ∈ C.J.closed → b'.alpha ∈ C.J.closed →
      ∀ m, ValidCounts b m → proportions b m ∈ ball C.π r →
        ∀ y, C.D.countStep m (wCounts b m) y = C.D.countStep m (wCounts b' m) y) ∧
  ∃ c : Program, exactList C.D C.J c

def permanentComparison (C : Construction d) (S : Set ℝ) (V₀ c : ℝ) : Prop :=
  C.low.val = C.C₂.val + 1 ∧ 0 < c ∧ ∃ M : ℝ, 0 < M ∧
  uniformLarge S fun b => ∀ ι,
    Real.exp (-M*b.N) ≤ V₀ - C.D.hard b ι ∧
    V₀ - C.D.hard b ι ≤ V₀ - C.permanent b ι ∧
    V₀ - C.permanent b ι ≤ Real.exp (-c*b.N)

def logBounds (C : Construction d) (S : Set ℝ) : Prop :=
  ∃ a : ℝ, 0 < a ∧ uniformLarge S fun b => ∀ ι,
    let w := (Real.log b.N) ^ (-a)
    w ≤ C.D.gap b ι ∧ C.D.gap b ι ≤ 1-w

def transferFormula (C : Construction d) : Prop :=
  ∀ S : Set ℝ, IsCompact S → S ⊆ C.regularQuotas → ∀ ε : ℝ, 0 < ε →
    uniformLarge S fun b => ∀ ι, |C.D.gap b ι - C.predicted b| ≤ ε

def transfer (C : Construction d) : Prop :=
  transferData C ∧ transferDynamics C ∧
  (∃ c, permanentComparison C C.J.closed C.Vstar c) ∧ transferFormula C ∧ logBounds C C.J.closed

def theorem4_2 : Prop := ∃ d, ∃ C : Construction d, transfer C

/-- Piecewise linear on a finite cover by closed polyhedral cones. -/
def coneLinear (g : V d → ℝ) : Prop :=
  ∃ (k : ℕ) (normal : Fin k → List (V d)) (coef : Fin k → V d),
    (∀ x, ∃ i, ∀ v ∈ normal i, 0 ≤ dot v x) ∧
    ∀ i x, (∀ v ∈ normal i, 0 ≤ dot v x) → g x = dot (coef i) x

def fixedLocalMaps (C : Construction d) {k : ℕ} (L : AffineList d k) : Prop :=
  ∃ (r : ℝ) (U : Fin k → V d → V d) (W : Fin k → V d → Occupation d),
    0 < r ∧
    (∀ j, U j 0 = 0 ∧ W j 0 = 0 ∧
      (∀ i, coneLinear (fun v => U j v i)) ∧
      (∀ i a, coneLinear (fun v => W j v i a))) ∧
    ∀ j, ∀ q ∈ C.I.closed, ∀ v, mass v = 0 → tv v 0 < r →
      simplex (L.site q j + v) ∧
      C.D.fluid q (L.site q j + v) = L.site q (L.perm j) + U j v ∧
      z q (L.site q j + v) = z q (L.site q j) + W j v

/-- Proposition 4.3 for this same construction. The code for the interval and
list is finite and the radius is independent of both site and quota. -/
def localStructure (C : Construction d) : Prop :=
  C.I.nontrivial ∧ C.I.closed ⊆ C.J.inside ∧ C.quotaAt boundaryLimit ∈ C.I.inside ∧
  ∃ (k : ℕ) (L : AffineList d k), L.complete C.D C.I ∧ fixedLocalMaps C L ∧
    ∃ c : Program, Prints c (C.arm.code, C.J.code, C.L) (C.I.code, L.code)

def proposition4_3 : Prop := ∃ d, ∃ C : Construction d, transfer C ∧ localStructure C

end Competing.Candidate
