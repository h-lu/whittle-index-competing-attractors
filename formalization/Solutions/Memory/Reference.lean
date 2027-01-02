module
public import Solutions.Memory.Mixing

/-! Transport the rational reference kernel and its common stationary
row to the numbered arm. Row vectors in Lean correspond to the paper's
column probabilities. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset
open scoped Classical
namespace Competing.Memory.Hardware
open Node Mass
variable {m p : ℕ} (A : Hardware m p)

def row (i j : State (size m p)) : ℚ :=
  coeff (A.step (normal (num.symm i)) (num.symm i)) (num.symm j)

def π : V (size m p) := realVec A.πQ

theorem π_apply (i) : A.π i = (A.πQ i : ℝ) := rfl

theorem row_sum (i) (f : Node m p → ℚ) :
    ∑ j, A.row i j * f (num.symm j) = A.evolve normal f (num.symm i) := by
  rw [← num.sum_comp]
  simpa only [row,evolve,Equiv.symm_apply_apply] using
    basis (A.step (normal (num.symm i)) (num.symm i)) f

theorem stationary_test (f : Node m p → ℚ) :
    ∑ i, A.πQ i * f (num.symm i) = A.station f := by
  rw [← num.sum_comp]
  simpa only [πQ,Equiv.symm_apply_apply] using basis A.station f

namespace Legal
variable {A} (h : A.Legal)

def Q : FinChain (State (size m p)) where
  P i j := A.row i j
  nonneg _ _ := Rat.cast_nonneg.mpr (h.step_pos ..).le
  total i := by
    rw [← Rat.cast_sum,show ∑ j, A.row i j = 1 from
      (reindex _ num).trans (h.step_total ..),Rat.cast_one]

include h

theorem Q_entry (i j) : h.Q.P i j = A.row i j := rfl

theorem Q_total (i j) : 0 < h.Q.P i j := Rat.cast_pos.mpr (h.step_pos ..)

theorem Q_row (v : QVec (size m p)) (i j) :
    (A.arm v).real.P (normal (num.symm i)) i j = h.Q.P i j := rfl

theorem π_pos (i) : 0 < A.π i := Rat.cast_pos.mpr (h.station_pos _)

theorem simplex : Competing.simplex A.π := by
  refine ⟨fun i => (h.π_pos i).le,?_⟩
  simp only [mass,π_apply,← Rat.cast_sum,πQ,reindex,h.station_prob.2,Rat.cast_one]

theorem Q_pow (n) (i j) :
    (h.Q.mat ^ n) i j = (A.iterate n (flag (num.symm j)) (num.symm i) : ℝ) := by
  induction n generalizing i with
  | zero =>
    change _ = (flag (num.symm j) (num.symm i) : ℝ)
    rw [pow_zero,Matrix.one_apply,flag]
    simp [eq_comm,apply_ite Rat.cast]
  | succ n ih =>
    rw [pow_succ',Matrix.mul_apply]
    simp only [ih]
    simp only [FinChain.mat,Matrix.of_apply,Q_entry,← Rat.cast_mul,← Rat.cast_sum]
    rw [row_sum]
    simp only [iterate,Function.iterate_succ_apply']

theorem reset_power (i j) : (h.Q.mat ^ (p+2)) i j = A.π j := by
  rw [Q_pow,h.iterate_eq];rfl

theorem invariant (j) : ∑ i, A.π i * h.Q.P i j = A.π j := by
  have he : ∑ i, A.πQ i * A.row i j = A.πQ j :=
    (A.stationary_test (A.evolve normal (flag (num.symm j)))).trans (h.equilibrium _)
  simp only [π_apply,Q_entry,← Rat.cast_mul,← Rat.cast_sum,he]

end Legal
end Competing.Memory.Hardware
