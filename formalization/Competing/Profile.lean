module
public import Competing.Construction
public import Competing.Tape
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-! The transfer formula (4.3)–(4.6), with the actual Gaussian comparison. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open ProbabilityTheory MeasureTheory
open scoped Classical
namespace Competing
attribute [local instance] Competing.tv._proof_1
def boundaryLimit : ℝ := 1 / Real.sqrt 2
def boundary (e : ℕ) : ℝ := boundaryLimit - 1 / (2 : ℝ)^(e+4)
def boundaries : Set ℝ := insert boundaryLimit (Set.range boundary)

def programAt (x : ℝ) : ℕ :=
  let S : Set ℕ := {e | 1 ≤ e ∧ boundary (e-1) < x ∧ x < boundary e}
  if S.Nonempty then sInf S else 0

def stage (N : ℕ) : ℕ := ⌊Real.sqrt (Real.logb 2 (Real.logb 2 N))⌋₊

namespace Construction
variable {d : ℕ} (C : Construction d)

def selectProb (u : ℝ) : ℝ :=
  (multivariateGaussian 0 C.sigma).real {w : V 2 | (1-u)*|w 0| < u*|w 1|}

def profile (u : ℝ) : ℝ :=
  ((C.L : ℝ)+1) * C.selectProb u / (1 + C.L * C.selectProb u)

def predicted (b : Budget) : ℝ :=
  C.profile (Tape.h (programAt (C.ξ b.alpha)) (stage b.N))

def regularQuotas : Set ℝ := C.J.closed \ (C.ξ ⁻¹' boundaries)

end Construction
end Competing
