module
public import Competing.Dynamics

/-! Definitions 3.2 and 3.5. These costs are used only for strictly positive rows.
Trees and their minima are used only on nonempty finite orbit lists. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace Competing

variable {d : ℕ}

def kl (v w : V d) : ℝ :=
  ∑ j, if 0 < v j then v j * Real.log (v j / w j) else 0

namespace Arm
variable (D : Arm d)

def oneCost (q : ℝ) (x y : V d) : ℝ :=
  sInf {c | ∃ v : State d → Bool → V d,
    (∀ i a, simplex (v i a)) ∧ (∑ i, ∑ a, z q x i a • v i a) = y ∧
    c = ∑ i, ∑ a, z q x i a * kl (v i a) (D.row i a)}

/-- Positive-length paths even for a return. No avoidance constraint. -/
def passage (q : ℝ) (x y : V d) : ℝ :=
  sInf {c | ∃ (n : ℕ) (p : ℕ → V d),
    0 < n ∧ p 0 = x ∧ p n = y ∧ (∀ j ≤ n, simplex (p j)) ∧
    c = ∑ j ∈ Finset.range n, D.oneCost q (p j) (p (j+1))}

def between (q : ℝ) (E F : Orbit d) : ℝ :=
  sInf {c | ∃ x ∈ E, ∃ y ∈ F, c = D.passage q x y}

def arc (q : ℝ) (E F : Orbit d) : ℝ :=
  if E = F then 0 else D.between q E F

/-- The root has a dummy self-loop, excluded from the sum. Every other vertex has
one exit and must reach the root. The empty sum gives zero for a single orbit. -/
def tree (q : ℝ) (E : Orbit d) : ℝ :=
  sInf {c | ∃ (S : Finset (Orbit d)) (f : Orbit d → Orbit d),
    (∀ F, F ∈ S ↔ D.orbit q F) ∧ E ∈ S ∧ f E = E ∧
    (∀ F ∈ S, f F ∈ S ∧ ∃ n : ℕ, f^[n] F = E) ∧
    c = ∑ F ∈ S.erase E, D.arc q F (f F)}

def u (q : ℝ) (E : Orbit d) : ℝ :=
  D.tree q E - sInf {t | ∃ F, D.orbit q F ∧ t = D.tree q F}

def rate (q : ℝ) (y : V d) : ℝ :=
  sInf {t | ∃ E, D.orbit q E ∧ t = D.u q E + D.between q E {y}}

def minimizing (q : ℝ) (E : Orbit d) : Prop := D.orbit q E ∧ D.u q E = 0

def minLosses (q : ℝ) : Set ℝ :=
  {v | ∃ E, D.minimizing q E ∧ v = D.orbitLoss q E}

/-- Strictly best also covers a sole vertex. A tie requires a distinct competitor. -/
def sole (q : ℝ) (p : V d) : Prop :=
  ∀ E, D.orbit q E → E ≠ {p} → D.tree q {p} < D.tree q E

def beaten (q : ℝ) (p : V d) : Prop :=
  ∃ E, D.orbit q E ∧ E ≠ {p} ∧ D.tree q E < D.tree q {p}

def tied (q : ℝ) (p : V d) : Prop :=
  D.minimizing q {p} ∧ ∃ E, D.minimizing q E ∧ E ≠ {p}

end Arm
end Competing
