module
public import Solutions.Birth.Threshold

/-! The fixed all-words state space permits a fully independent fair
reference distribution. Single-coordinate involutions suffice to
compute the required moments, including under conditioning. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset
open scoped Classical
namespace Competing.Memory.Birth
open Mass
variable {p : ℕ} {k l : Age p}

def rev (p : ℕ) : Word p ≃ Word p :=
  let f := fun w : Word p => fun k => !(w k)
  ⟨f,f,fun w => by simp [f],fun w => by simp [f]⟩

def turn (k : Age p) (w : Word p) : Word p :=
  fun i => if i = k then !(w i) else w i

@[simp] theorem at_turn (k : Age p) (w) : turn k w k = !(w k) := by simp [turn]

theorem away (h : l ≠ k) (w) : turn k w l = w l := by simp [turn,h]

theorem invol (k : Age p) : Function.Involutive (turn k) := by
  intro w
  ext i;by_cases hi : i = k <;> simp [turn,hi]

def spin (k : Age p) (w : Word p) := 2*readBit k w - 1

theorem spin_sign (k : Age p) (w) : spin k w = 1 ∨ spin k w = -1 := by
  cases h : w k <;> norm_num [spin,readBit,h]

@[simp] theorem spin_square (k : Age p) (w) : spin k w * spin k w = 1 := by
  rcases spin_sign k w with h|h <;> norm_num [h]

@[simp] theorem spin_turn (k : Age p) (w) : spin k (turn k w) = -spin k w := by
  cases h : w k <;> norm_num [spin,readBit,h]

theorem spin_away (h : l ≠ k) (w) : spin l (turn k w) = spin l w := by
  simp [spin,readBit,away h]

theorem flat_turn (k : Age p) (f : Word p → ℚ) :
    flat (Word p) (fun x => f (turn k x)) = flat (Word p) f :=
  flat_equiv ⟨_,_,invol k,invol k⟩ f

theorem mean_zero {f : Word p → ℚ} (h : ∀ w, f (turn k w) = -f w) :
    flat (Word p) f = 0 := by
  have he := flat_turn k f
  rw [show (fun w => f (turn k w)) = -f from funext h,map_neg] at he
  linarith

@[simp] theorem spin_mean (k : Age p) : flat (Word p) (spin k) = 0 :=
  mean_zero (spin_turn k)

theorem spin_pair (k l : Age p) :
    flat (Word p) (fun w => spin k w * spin l w) = if k = l then 1 else 0 := by
  by_cases h : k = l
  · subst k
    simp only [ite_true,spin_square,(flat_prob _).2]
  rw [ite_eq_right h]
  exact mean_zero (k := k) fun w => by simp [spin_away (Ne.symm h)]

theorem bit_mean (k : Age p) : flat (Word p) (readBit k) = 1/2 := by
  have hs : spin k = (2:ℚ) • readBit k - fun _ => 1 := rfl
  have h := spin_mean k
  rw [hs,map_sub,map_smul,(flat_prob _).2,smul_eq_mul] at h
  linarith

def dir (d : ℚ) : ℚ := if d < 0 then -1 else 1
def allowed (d : ℚ) (x : Bool) : Prop := x = decide (d < 0)
def gate (d : ℚ) (x : Bool) : ℚ := if allowed d x then 1 else 0

theorem allowed_turn (d : ℚ) (x : Bool) : allowed d (!x) ↔ ¬allowed d x := by
  cases x <;> simp [allowed]

theorem gate_turn (d : ℚ) (x : Bool) : gate d (!x) + gate d x = 1 := by
  unfold gate;rw [allowed_turn];split_ifs <;> norm_num

theorem half (k : Age p) (d : ℚ) (f : Word p → ℚ) (hf : ∀ w, f (turn k w) = f w) :
    flat (Word p) (fun w => gate d (w k) * f w) = flat (Word p) f / 2 := by
  let g := fun w : Word p => gate d (w k) * f w
  have he : (fun w => g (turn k w)) + g = f := by
    funext w
    simp only [g,Pi.add_apply,at_turn,hf,← add_mul,gate_turn,one_mul]
  have ht := congrArg (flat (Word p)) he
  rw [map_add,flat_turn] at ht
  change flat _ g = _
  linarith

theorem dir_abs (d) : dir d * |d| = d := by
  unfold dir;split
  next h => rw [abs_of_neg h];ring
  next h => rw [abs_of_nonneg (le_of_not_gt h),one_mul]

theorem effect {d : ℚ} {w : Word p} (h : allowed d (w k)) :
    readBit k (turn k w) - readBit k w = dir d := by
  unfold allowed at h
  rw [readBit,at_turn,h,readBit,h]
  by_cases hd : d < 0 <;> norm_num [dir,hd]

end Competing.Memory.Birth
