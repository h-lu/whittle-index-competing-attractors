module
public import Competing.Control

/-! The Poisson equation for the original count chain, and the actual advantage
of a feasible action at a count vector. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter
namespace Competing
variable {d : ℕ} {b : Budget}

abbrev Bias (d : ℕ) := Counts d → ℝ
def Arm.pushBias (D : Arm d) (h : Bias d) (x a : Counts d) : ℝ :=
  ∑ y : Draws x a, D.drawWeight y * h (destinations y)

def Arm.countCost (D : Arm d) (b : Budget) (x a : Counts d) : ℝ :=
  (∑ i, ∑ u, (groupSize x a i u : ℝ) * D.slack 0 i u) / b.N

def biasValues (b : Budget) (h : Bias d) : Set ℝ :=
  {v | ∃ x, ValidCounts b x ∧ h x = v}

def span (b : Budget) (h : Bias d) : ℝ :=
  sSup (biasValues b h) - sInf (biasValues b h)

namespace Construction
variable (C : Construction d)

def advantage (ι : Initial d b) (h : Bias d) (x a : Counts d) : ℝ :=
  h x - C.D.pushBias h x a + (C.Vstar - C.D.wValue b ι) - C.D.countCost b x a

/-- Fix off-grid values at zero. When the ball is empty on this grid, choose
the global minimum as origin. The advantages are independent of this choice. -/
def poisson (ι : Initial d b) (h : Bias d) : Prop :=
  let S := {v | ∃ x, ValidCounts b x ∧ proportions b x ∈ C.A₀ ∧ h x = v}
  (∀ x, ¬ValidCounts b x → h x = 0) ∧
  (∀ x, ValidCounts b x → C.advantage ι h x (wCounts b x) = 0) ∧
  (S.Nonempty → IsLeast S 0) ∧ (¬S.Nonempty → IsLeast (biasValues b h) 0)

def advantageAverage (ι : Initial d b) (h : Bias d) (σ : Policy d b) (T : ℕ) : ℝ :=
  (∑ t ∈ Finset.range T, C.D.expect σ ι t fun past x =>
    ∑ a, (σ past x a).toReal * C.advantage ι h (counts x) (activeCounts x a)) / T

end Construction
end Competing
