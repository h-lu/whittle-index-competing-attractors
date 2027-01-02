module
public import Solutions.Detector.Fees
public import Solutions.Assembly.Present

/-! The intermediate work values in the covariance calculation.
One nonreturning switch delay is one. Every returned value,
including both outputs, is zero. The mask reads a subtracted tape. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Function
open scoped Classical
namespace Competing.Calendar
open Memory Memory.Calibration
variable {n : ℕ} {r : ℕ}
namespace Logic
variable {Y : Type} [Fintype Y]

structure Quiet (P : Program Y) (v : Y → ℚ) : Prop where
  unit : ∀ i, (v i : ℝ) ∈ Set.Icc (0:ℝ) 1
  silent : ∀ a, v (P.out a) = 0
  eqn : ∀ r ∈ Set.Icc (0:ℝ) 1, ∀ i, read (P.step 1 1 r 0 (fun j => v j) i) = v i

end Logic
namespace Assembly.Spec
open Wire Line
variable {I : Type} [Fintype I] (S : Spec I)

def rest (i : S.Wire) : ℚ := if i = sync .ready then 1 else 0

theorem link_rest (k e) : S.linkValue (fun j => S.rest j) k e = 0 := by
  unfold linkValue
  cases k
  · cases e <;> simp [link,rest]
  rw [link];split <;> simp [rest]

theorem quiet : Logic.Quiet S.program S.rest := by
  constructor
  · intro i;unfold rest;split <;> simp
  · intro a;change S.rest (emit a) = 0;simp [rest]
  intro r hr i
  rw [program,Line.update,add_sub_cancel_right]
  cases i with
  | sync j =>
    cases j <;> norm_num [row,syncRow,rest,read,Memory.clip]
    rw [max_eq_right (neg_nonpos.mpr hr.1),min_eq_right zero_le_one]
  | bank j =>
    rw [row,at_add,at_smul,link_free,S.link_rest,mul_zero,zero_add]
    cases j with
    | scale | weight => simp [sourceRow,rest,read,Memory.clip]
    | data i => rw [sourceRow];cases S.source i <;> simp [rest,read,Memory.clip]
  | layer k e =>
    rw [row,eval_pre]
    cases e.val <;> simp only [Form.pre,S.link_rest] <;> simp [rest,read,Memory.clip]
  | shift i j => rw [row];split <;> simp [rest,read,Memory.clip]
  | _ => simp [row,rest,read,Memory.clip]

end Assembly.Spec
end Competing.Calendar
