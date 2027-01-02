module
public import Competing.Dynamics

/-! Charged one-arm process and piecewise affine descriptions for §2. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter
namespace Competing
abbrev SinglePast (d : ℕ) := List (State d × Bool)
abbrev SinglePolicy (d : ℕ) := SinglePast d → State d → PMF Bool
variable {d : ℕ}

def Arm.singleSum (D : Arm d) (ν : ℝ) (σ : SinglePolicy d) :
    ℕ → SinglePast d → State d → ℝ
  | 0, _, _ => 0
  | n+1, h, i => ∑ a, (σ h i a).toReal *
      (D.r a i - ν * bit a + ∑ j, D.P a i j * D.singleSum ν σ n ((i,a)::h) j)

def Arm.singleAverage (D : Arm d) (ν : ℝ) (σ : SinglePolicy d)
    (ι : PMF (State d)) (n : ℕ) : ℝ :=
  (∑ i, (ι i).toReal * D.singleSum ν σ n [] i) / n

def Arm.singleOpt (D : Arm d) (ν : ℝ) (ι : PMF (State d)) : ℝ :=
  ⨆ σ, limsup (D.singleAverage ν σ ι) atTop

/-- All scalar coordinates are continuous and affine with rational data on a
finite rational cover. A common refinement works for the finite list of coordinates. -/
def piecewiseQA (f : ℝ → ℝ) : Prop :=
  ContinuousOn f (Set.Ioo 0 1) ∧
  ∃ pieces : List (Segment × ℚ × ℚ),
    (∀ q ∈ Set.Ioo (0 : ℝ) 1, ∃ t ∈ pieces, q ∈ t.1.closed) ∧
    ∀ t ∈ pieces, ∀ q ∈ Set.Ioo (0 : ℝ) 1, q ∈ t.1.closed →
      f q = (t.2.1 : ℝ) + q * t.2.2

def optimum (D : Arm d) (q : ℝ) (w : Occupation d) : Prop :=
  D.feasibleLP q w ∧ D.payoffLP w = D.relaxed q

end Competing
