module
public import Solutions.Detector.Routing

/-! The two signed averages of the first summation groups, on the
actual physical copy set. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Function
open scoped Classical
namespace Competing.Calendar
open Memory Memory.Calibration
variable {n : ℕ} {r : ℕ}
namespace Logic.Table
open Gate
variable {Y : Type} [Fintype Y] (U : Table Y) {w δ : ℚ}

def channel (a b : Bool) (j : Fin U.circuit.n) :=
  if U.circuit.group j = first a b then 1/(U.circuit.copies : ℚ) else 0

def coeff (a : Bool) (j : Fin U.circuit.n) := U.channel a true j - U.channel a false j

def projection (w δ : ℚ) := seen U.coeff (U.circuit.layout.board w δ)

theorem count_first (a b) : U.circuit.number (first a b) = U.circuit.copies := by
  rw [Circuit.number]
  simp [circuit]

theorem total_channel (a b) : ∑ j, U.channel a b j = 1 := by
  rw [show U.channel a b = fun j => if U.circuit.group j = first a b then
      1/(U.circuit.copies:ℚ) else 0 from rfl,← sum_filter,sum_const,nsmul_eq_mul]
  have h : (univ.filter fun j => U.circuit.group j = first a b).card = U.circuit.copies :=
    (U.circuit.pool_size (first a b)).trans (U.count_first a b)
  have hp : 0 < (U.circuit.copies:ℚ) := Nat.cast_pos.mpr
    (lt_of_lt_of_le (by norm_num) U.circuit.large)
  rw [h,mul_one_div_cancel hp.ne']

theorem total_coeff (a) : ∑ j, U.coeff a j = 0 := by
  simp [coeff,sum_sub_distrib,U.total_channel]

theorem support {a j} (h : U.coeff a j ≠ 0) :
    ∃ b, U.circuit.group j = first a b := by
  by_contra! ht
  simp [coeff,channel,ht] at h

theorem positive_copy {a j} (h : U.circuit.group j = first a true) : 0 < U.coeff a j := by
  have ht : 0 < U.circuit.copies := lt_of_lt_of_le (by norm_num) U.circuit.large
  simp [coeff,channel,h,ht]

theorem other_copy {a b j} (h : U.circuit.group j = first b true) (hs : a ≠ b) :
    U.coeff a j = 0 := by simp [coeff,channel,h,Ne.symm hs]

theorem negative {i j : Fin U.circuit.n} {a b}
    (hi : U.circuit.group i = input) (hj : U.circuit.group j = first a b) :
    U.circuit.matrix i (j.succ,false) = -1 / U.circuit.abundance := by
  have h₁ : i ≠ j := by rintro rfl;rw [hi] at hj;contradiction
  have h₂ : U.circuit.group j ≠ U.circuit.inp := by rw [hj];simp [circuit]
  rw [Circuit.direct,Circuit.edgeValue,ite_eq_right h₁,Circuit.part,
    show U.circuit.group i = U.circuit.inp from hi,Circuit.unchanged _ h₂,
    Circuit.pool_size,Circuit.input_count,show U.circuit.inp = input from rfl,U.comp _ h₂,hj]
  simp

theorem tape_zero {i j : Fin U.circuit.n} {a b}
    (hi : U.circuit.group i = tape) (hj : U.circuit.group j = first a b) :
    U.circuit.matrix i (j.succ,false) = 0 := by
  rw [Circuit.direct,Circuit.edgeValue]
  split
  · rfl
  rw [Circuit.part,hi,hj]
  change U.coef tape (first a b) false / _ = _
  simp [coef,main,guarded,pair,Logic.wire]

end Logic.Table
end Competing.Calendar
