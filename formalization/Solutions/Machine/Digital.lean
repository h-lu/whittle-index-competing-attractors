module
public import Solutions.Machine.Registers

/-! Conditional selection and unary counting by exact clips.
All Boolean tests in the control flow read digital coordinates. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Function
namespace Competing.Calendar.Machine

variable {X Y Z W : Type} [Reg X] [Reg Y] [Reg Z] [Reg W]


def unary : ℕ → ℝ
  | 0 => 0
  | n+1 => unary n/2+1/2

theorem unary_bound (n : ℕ) : unary n ∈ Set.Icc (0:ℝ) 1 := by
  induction n with
  | zero => simp [unary]
  | succ k ih => rw [unary];constructor <;> linarith [ih.1,ih.2]

instance : Reg ℕ where
  Port := Unit
  code n _ := unary n
  unit n _ := unary_bound n

namespace Simple
variable {f : X → Y} {g : X → Y} {p q : X → Bool} {n : X → ℕ}

theorem bitwise (hp : Simple p) : Componentwise (fun x => bit (p x)) := hp ()
theorem count (hn : Simple n) : Componentwise (fun x => unary (n x)) := hn ()

theorem branch (hp : Simple p) (hf : Simple f) (hg : Simple g) :
    Simple (fun x => if p x then f x else g x) := by
  intro i
  have h₁ := Componentwise.mix 1 1 (-1) (hf i) hp.bitwise
  have h₂ := Componentwise.mix 1 (-1) 0 (hg i) hp.bitwise
  refine (Componentwise.mix 1 1 0 h₁ h₂).congr fun x => ?_
  have h := Reg.unit (g x) i
  have h' := Reg.unit (f x) i
  cases he : p x
  · simp only [he,bit,Bool.false_eq_true,ite_false,Rat.cast_one,Rat.cast_neg,Rat.cast_zero,
      one_mul,add_zero,mul_zero]
    rw [read_zero (by linarith [h'.2] : code (f x) i + -1 ≤ 0),read_of_mem h,zero_add,read_of_mem h]
  simp only [he,bit,ite_true,Rat.cast_one,Rat.cast_neg,Rat.cast_zero,one_mul,
    add_zero,mul_one,add_neg_cancel_right]
  rw [read_of_mem h',read_zero (by linarith [h.2] : code (g x) i + -1 ≤ 0),add_zero,read_of_mem h']

theorem both (hp : Simple p) (hq : Simple q) : Simple (fun x => p x && q x) := by
  simpa using hp.branch hq (bool false)

theorem flip (hp : Simple p) : Simple (fun x => !(p x)) := by
  simpa using hp.branch (bool false) (bool true)

theorem either (hp : Simple p) (hq : Simple q) : Simple (fun x => p x || q x) := by
  simpa using hp.branch (bool true) hq

theorem inc (hn : Simple n) : Simple (fun x => n x+1) := by
  intro i
  refine (hn.count.lin (1/2) (1/2)).congr fun x => ?_
  change _ = unary (n x+1)
  rw [← read_of_mem (unary_bound (n x+1))]
  congr 1
  rw [unary];push_cast;ring

theorem nat (k : ℕ) : Simple (fun _ : X => k) := by
  induction k with
  | zero => exact fun _ => ⟨.const 0,fun _ => by
      change read ((0:ℚ):ℝ) = unary 0
      simp [unary,read,Memory.clip]⟩
  | succ k ih => exact ih.inc

theorem dec (hn : Simple n) : Simple (fun x => n x-1) := by
  intro i
  refine (hn.count.lin 2 (-1)).congr fun x => ?_
  change _ = unary (n x-1)
  cases n x
  · norm_num [unary,read,Memory.clip]
  next k =>
    rw [Nat.add_sub_cancel,unary]
    push_cast
    rw [show 2*(unary k/2+1/2)+ -1 = unary k by ring,read_of_mem (unary_bound k)]

theorem pos (hn : Simple n) : Simple (fun x => decide (0 < n x)) := by
  intro i
  refine (hn.count.lin 2 0).congr fun x => ?_
  change _ = bit (decide (0 < n x))
  cases n x
  · norm_num [bit,unary,read,Memory.clip]
  next k =>
    norm_num [unary,bit]
    exact read_one (by linarith [(unary_bound k).1])

theorem zero (hn : Simple n) : Simple (fun x => decide (n x = 0)) := by
  have he : (fun x => decide (n x = 0)) = (fun x => !(decide (0 < n x))) := by
    funext x;cases n x <;> simp
  rw [he]
  exact hn.pos.flip

end Simple
end Competing.Calendar.Machine
