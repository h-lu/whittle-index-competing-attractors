module
public import Solutions.Memory.Number
public import Mathlib.Tactic.DeriveFintype

/-! Finite states. There are m controller positions strictly above D₀.
The word length is p+1, with ages numbered from zero. A word family
records which action was used at birth. Action-independent controllers
share the same family for both choices. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Function
open scoped Classical
namespace Competing.Memory

abbrev Ctrl (m : ℕ) := Fin (m+3)
abbrev Age (p : ℕ) := Fin (p+1)
abbrev Word (p : ℕ) := Age p → Bool

def d0 (m : ℕ) : Ctrl m := ⟨m,by omega⟩
def c1 (m : ℕ) : Ctrl m := ⟨m+1,by omega⟩
def c2 (m : ℕ) : Ctrl m := ⟨m+2,by omega⟩

inductive Node (m p : ℕ)
  | ctrl (i : Ctrl m)
  | slot (a : Bool) (w : Word p) (k : Age p)
  | pool (u : Bool)
  | spare
  deriving Fintype, DecidableEq

variable {m p : ℕ}
open Node

abbrev size (m p : ℕ) := Fintype.card (Node m p)

def key : Node m p → ℕ
  | ctrl i => 3+i.val
  | slot a w k =>
      if w k then (if a then 0 else 2)
      else if a then (if w = (fun _ => false) ∧ k = 0 then m+6 else m+7)
      else m+9
  | pool u => if u then 1 else m+8
  | spare => m+8

def num : Node m p ≃ State (size m p) := number key
def first : Node m p := slot true (fun _ => false) 0
def mate : Node m p := slot true (fun _ => true) 0

def ref (i : Ctrl m) : Bool := decide (i ≤ d0 m)
def top : Node m p → Bool
  | ctrl _ => false
  | slot _ w k => w k
  | pool u => u
  | spare => false

def above : Node m p → Bool
  | ctrl i => ref i
  | slot _ w k => w k
  | pool u => u
  | spare => false

@[simp] theorem key_first : key (first : Node m p) = m+6 := by simp [first,key]

theorem slot_rank (a : Bool) (w : Word p) (k : Age p) :
    (w k = true ∧ key (slot a w k : Node m p) ≤ 2) ∨
    (w k = false ∧ m+6 ≤ key (slot a w k : Node m p)) := by
  cases hv : w k <;> simp [key,hv] <;> split_ifs <;> omega

theorem unique_ctrl (i : Ctrl m) (x : Node m p) (h : key x = key (ctrl i : Node m p)) :
    x = ctrl i := by
  change key x = 3+i.val at h
  cases x with
  | ctrl j => rw [key] at h; exact congrArg _ (Fin.ext (Nat.add_left_cancel h))
  | slot a w k => have := slot_rank (m := m) a w k;omega
  | pool u => cases u <;> simp [key] at h <;> omega
  | spare => rw [key] at h;omega

theorem unique_first (x : Node m p) (h : key x = key (first : Node m p)) : x = first := by
  rw [key_first] at h
  cases x with
  | ctrl j => rw [key] at h;omega
  | pool u => cases u <;> simp [key] at h
  | spare => rw [key] at h;omega
  | slot a w k =>
    cases a
    · simp [key] at h;split at h <;> omega
    simp only [key,↓reduceIte] at h
    split at h
    · omega
    split at h
    next he => rw [he.1,he.2];rfl
    omega

def D₀ (m p : ℕ) : State (size m p) := num (ctrl (d0 m))
def C₁ (m p : ℕ) : State (size m p) := num (ctrl (c1 m))
def C₂ (m p : ℕ) : State (size m p) := num (ctrl (c2 m))
def low (m p : ℕ) : State (size m p) := num first

theorem neighbors (m p : ℕ) :
    (C₁ m p).val = (D₀ m p).val + 1 ∧ (C₂ m p).val = (C₁ m p).val + 1 ∧
    (low m p).val = (C₂ m p).val + 1 := by
  exact ⟨consecutive key (by simp [key,d0,c1];omega) (unique_ctrl (d0 m)) (unique_ctrl (c1 m)),
    consecutive key (by simp [key,c1,c2];omega) (unique_ctrl (c1 m)) (unique_ctrl (c2 m)),
    consecutive key (by rw [key_first];simp [key,c2];omega) (unique_ctrl (c2 m)) unique_first⟩

theorem top_iff (x : Node m p) : top x = true ↔ key x < 3 := by
  cases x with
  | slot a w k => rcases slot_rank (m := m) a w k with ⟨h,h'⟩|⟨h,h'⟩ <;> rw [top,h] <;> simp <;> omega
  | pool u => cases u <;> simp [top,key]
  | _ => simp [top,key]

theorem above_iff (x : Node m p) : above x = true ↔ num x ≤ D₀ m p := by
  have he : above x = true ↔ key x ≤ 3+m := by
    cases x with
    | slot a w k => rcases slot_rank (m := m) a w k with ⟨h,h'⟩|⟨h,h'⟩ <;>
        rw [above,h] <;> simp <;> omega
    | ctrl i => simp [above,ref,Fin.le_def,d0,key]
    | pool u => cases u <;> simp [above,key] <;> omega
    | spare => simp [above,key];omega
  rw [he]
  refine ⟨fun hx => ?_,fun hx => weak_order key hx⟩
  rcases hx.eq_or_lt with h|h
  · rw [unique_ctrl (d0 m) x h];exact le_rfl
  exact (order key (y := ctrl (d0 m)) h).le

end Competing.Memory
