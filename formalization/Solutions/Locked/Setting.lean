module
public import Solutions.Locked.Scalar

/-! Finite rational test for the locked setting. The only coordinate
varying continuously in the setting is the input. The ordinary
coefficient of the input in the reader includes both uses. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset
open scoped Classical
namespace Competing.Calendar.Circuit
variable {X : Type} [Fintype X] (C : Circuit X) (on : X → Bool)

def atZero (x : X) : ℚ :=
  if x = C.inp then 1/2 else if on x then 1 else 0

def locked (r : ℝ) (x) :=
  (C.atZero on x:ℝ) - if x = C.inp then r else 0

def score (y : X) : ℚ :=
  1/2 - (if y = C.inp then 0 else C.cost y) + (if C.ext y then 12 else 0) +
    ∑ x, C.coef x y false * C.atZero on x

def pre (r : ℝ) (y) :=
  1/2 - r - (if y = C.inp then 0 else (C.cost y:ℝ)) + (if C.ext y then 12 else 0) +
    C.weighted (C.locked on r) y false

structure Setting : Prop where
  valid : C.Valid
  pure : C.ext C.inp = false
  silent : on C.fire = false
  off : on C.tape = false
  compensation : ∀ x, x ≠ C.inp → C.coef C.inp x false = if x = C.tape then -2 else -1
  signs : ∀ x, x ≠ C.inp → if on x then 5/4 ≤ C.score on x else C.score on x ≤ -1/4

theorem pre_affine (r x) : C.pre on r x =
    (C.score on x:ℝ) - (1 + C.coef C.inp x false)*r := by
  have hh (y) : C.coef y x false * C.locked on r y =
      (C.coef y x false:ℝ) * C.atZero on y -
        if y = C.inp then (C.coef y x false:ℝ)*r else 0 := by
    rw [locked,mul_sub,mul_ite,mul_zero]
  rw [pre,score,weighted]
  simp only [hh,sum_sub_distrib,sum_ite_eq',mem_univ,ite_true]
  push_cast
  simp only [apply_ite Rat.cast,Rat.cast_ofNat,Rat.cast_zero]
  ring

omit [Fintype X] in
theorem locked_input (r) : C.locked on r C.inp = 1/2 - r := by simp [locked,atZero]

omit [Fintype X] in
theorem locked_const {x} (hx : x ≠ C.inp) (r) :
    C.locked on r x = if on x then 1 else 0 := by
  simp [locked,atZero,hx];split <;> simp_all

omit [Fintype X] in
theorem bounds {r : ℝ} (hr : |r| ≤ 1/10) (x) :
    C.locked on r x ∈ Set.Icc (0:ℝ) 1 := by
  by_cases he : x = C.inp
  · rw [he,locked_input];constructor <;> linarith [(abs_le.mp hr).1,(abs_le.mp hr).2]
  rw [C.locked_const on he];split <;> norm_num

variable {C on}
namespace Setting
variable (h : C.Setting on)
include h

theorem fire (r) : C.locked on r C.fire = 0 := by
  rw [C.locked_const on h.valid.source.symm,h.silent,ite_eq_right (by decide)]

theorem input (r) : C.pre on r C.inp = 1/2 - r := by
  simp [pre,weighted,h.pure,h.valid.noInput]

theorem tape (r) : C.pre on r C.tape = (C.score on C.tape:ℝ) + r := by
  rw [C.pre_affine,h.compensation _ h.valid.reader,ite_eq_left rfl];push_cast;ring

theorem other {x} (hx : x ≠ C.inp) (ht : x ≠ C.tape) (r) :
    C.pre on r x = (C.score on x:ℝ) := by
  rw [C.pre_affine,h.compensation _ hx,ite_eq_right ht];push_cast;ring

theorem unchanged {x} (hx : x ≠ C.inp) {r : ℝ} (hr : |r| ≤ 1/10) :
    if on x then 11/10 ≤ C.pre on r x else C.pre on r x ≤ -1/10 := by
  have he : |C.pre on r x - (C.score on x:ℝ)| ≤ 1/10 := by
    by_cases ht : x = C.tape
    · rw [ht,h.tape,add_sub_cancel_left];exact hr
    rw [h.other hx ht,sub_self,abs_zero];norm_num
  have hh := h.signs x hx
  split
  next hv =>
    rw [ite_eq_left hv] at hh
    have hc := (Rat.cast_le (K := ℝ)).mpr hh
    push_cast at hc;linarith [(abs_le.mp he).1]
  next hv =>
    rw [ite_eq_right hv] at hh
    have hc := (Rat.cast_le (K := ℝ)).mpr hh
    push_cast at hc;linarith [(abs_le.mp he).2]

theorem exact {r : ℝ} (hr : |r| ≤ 1/10) (x) :
    C.locked on r x = read (C.pre on r x) := by
  by_cases hx : x = C.inp
  · rw [hx,h.input,← C.locked_input on]; exact (read_of_mem (C.bounds _ hr _)).symm
  have hh := h.unchanged hx hr
  rw [C.locked_const on hx]
  split_ifs at hh ⊢
  · exact (read_one (by linarith)).symm
  exact (read_zero (by linarith)).symm

end Setting
end Competing.Calendar.Circuit
