module
public import Solutions.Memory.Realize

/-! The evolution conditional on survival follows a word exactly, then
forgets its starting position. Every controller, the extra state and the
two pool states obey the same final bound. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Function
open scoped Classical
namespace Competing.Memory.Hardware
open Node Mass
variable {m p n : ℕ} (A : Hardware m p)

def run (f : Node m p → ℚ) (x : Node m p) := A.go (normal x) x f

abbrev roll (n : ℕ) := A.run^[n]
abbrev iterate (n : ℕ) := (A.evolve normal)^[n]

theorem roll_succ (n f x) : A.roll (n+1) f x = A.go (normal x) x (A.roll n f) := by
  rw [roll,iterate_succ_apply'];rfl

theorem roll_pool (n) (f : Node m p → ℚ) :
    coin m p (A.roll n f) = coin m p f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [coin_apply,roll_succ,roll_succ,go,go,ih]
    ring

theorem roll_position (f : Node m p → ℚ) (a : Bool) (w : Word p) (k : Age p) (n : ℕ) :
    A.roll n f (slot a w k) =
      if h : k.val + n < p+1 then f (slot a w ⟨k.val+n,h⟩) else coin m p f := by
  induction n generalizing k with
  | zero =>
    rw [dite_eq_left (show k.val + 0 < p+1 from k.isLt)]
    rfl
  | succ n ih =>
    rw [roll_succ,go]
    split
    next h =>
      rw [atom_apply,ih]
      simp only [add_right_comm k.val 1,add_assoc]
    next h => rw [A.roll_pool,dite_eq_right (by omega : ¬ k.val + (n+1) < p+1)]

theorem roll_word (i a) (k : Age p) (f : Node m p → ℚ) :
    A.word i a 0 (A.roll k.val f) = A.word i a k f := by
  unfold word
  rw [push_apply,push_apply]
  congr 1
  funext w
  simp [roll_position,not_lt.mpr (show k.val ≤ p by omega)]

theorem roll_controller (i) (k : Age p) (f : Node m p → ℚ) :
    A.roll (k.val+1) f (ctrl i) = A.word i (ref i) k f := by
  rw [roll_succ,normal,go,roll_word]

theorem roll_spare (k : Age p) (f : Node m p → ℚ) :
    A.roll (k.val+1) f spare = A.fair (fun w => f (slot true w k)) := by
  rw [roll_succ,go,push_apply]
  congr 1
  funext w
  simp [roll_position,not_lt.mpr (show k.val ≤ p by omega)]

theorem roll_end (a : Bool) (w : Word p) (k : Age p) (n : ℕ) (h : p+1 ≤ k.val+n) (f) :
    A.roll n f (slot a w k) = coin m p f := by rw [roll_position,dite_eq_right (not_lt.mpr h)]

namespace Legal
variable {A} (h : A.Legal)
include h

theorem erase (f) (x : Node m p) : A.roll (p+2) f x = coin m p f := by
  cases x with
  | slot a w k => exact A.roll_end _ _ _ _ (by omega) _
  | pool u => rw [roll_succ,go,roll_pool]
  | ctrl i =>
    rw [roll_succ,go,word,push_apply,Function.comp_def]
    simp_rw [A.roll_end _ _ _ (p+1) (by simp)]
    exact prob_const (h.prob ..) _
  | spare =>
    rw [roll_succ,go,push_apply,Function.comp_def]
    simp_rw [A.roll_end _ _ _ (p+1) (by simp)]
    exact prob_const h.extra _

theorem erase_effect (i) (k : Age p) (f) (n : ℕ) (hn : p+1 ≤ k.val+n) :
    A.effect i k (A.roll n f) = 0 := by
  rw [effect_apply,word,word,push_apply,push_apply,Function.comp_def,Function.comp_def]
  simp_rw [A.roll_end _ _ k n hn,prob_const (h.prob ..)]
  ring

end Legal
end Competing.Memory.Hardware
