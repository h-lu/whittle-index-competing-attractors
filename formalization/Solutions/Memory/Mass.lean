module
public import Solutions.Memory.States

/-! Signed rational masses via integration against finite tests. The
basis identity connects these formulas to transition and response rows. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset
open scoped Classical
namespace Competing.Memory
variable {X Y : Type}

abbrev Mass (X : Type) := (X → ℚ) →ₗ[ℚ] ℚ

namespace Mass

def atom (x : X) : Mass X := LinearMap.proj x
@[simp] theorem atom_apply (x : X) (f : X → ℚ) : atom x f = f x := rfl

def flag (x y : X) : ℚ := if x = y then 1 else 0
def coeff (u : Mass X) (x : X) := u (flag x)
def plus (u : Mass X) : Prop := ∀ f, (∀ x, 0 ≤ f x) → 0 ≤ u f
def prob (u : Mass X) : Prop := plus u ∧ u (fun _ => 1) = 1

theorem plus_coeff {u : Mass X} (hu : plus u) (x) : 0 ≤ coeff u x :=
  hu _ (fun i => by unfold flag;split <;> norm_num)

def push (u : Mass X) (w : X → Y) : Mass Y where
  toFun f := u (f ∘ w)
  map_add' f g := u.map_add (f ∘ w) (g ∘ w)
  map_smul' a f := u.map_smul a (f ∘ w)

@[simp] theorem push_apply (u : Mass X) (w : X → Y) (f : Y → ℚ) :
    push u w f = u (f ∘ w) := rfl

theorem push_prob {u : Mass X} (hu : prob u) (w : X → Y) : prob (push u w) :=
  ⟨fun _ hf => hu.1 _ (fun i => hf (w i)),hu.2⟩

variable [Fintype X]

def weights (p : X → ℚ) : Mass X where
  toFun f := ∑ x, p x * f x
  map_add' f g := by simp [mul_add,sum_add_distrib]
  map_smul' a f := by simp [mul_sum,mul_left_comm]

@[simp] theorem weights_apply (p f : X → ℚ) : weights p f = ∑ x, p x * f x := rfl

@[simp] theorem weights_coeff (p : X → ℚ) (x : X) : coeff (weights p) x = p x := by
  simp [coeff,flag]

theorem basis (u : Mass X) (f : X → ℚ) : ∑ x, coeff u x * f x = u f := by
  have he : ∑ x, f x • flag x = f := by
    ext i
    simp [flag]
  conv_rhs => rw [← he]
  simp only [coeff,map_sum,map_smul,smul_eq_mul,mul_comm]

theorem total (u : Mass X) : ∑ x, coeff u x = u (fun _ => 1) := by
  simpa using basis u (fun _ => 1)

theorem value_const (u : Mass X) (v : ℚ) : u (fun _ => v) = u (fun _ => 1) * v := by
  rw [← basis,← total,← sum_mul]

theorem prob_const {u : Mass X} (h : prob u) (v : ℚ) : u (fun _ => v) = v := by
  rw [value_const,h.2,one_mul]

theorem restricted (u : Mass X) (s : Finset X) :
    ∑ x ∈ s, coeff u x = u (fun x => if x ∈ s then 1 else 0) := by
  rw [← basis]
  simp

variable [Fintype Y]

theorem change (u : Mass X) (e : X ≃ Y) (f : Y → ℚ) :
    ∑ y, coeff u (e.symm y) * f y = u (f ∘ e) := by
  rw [← e.sum_comp]
  simpa using basis u (f ∘ e)

theorem reindex (u : Mass X) (e : X ≃ Y) :
    ∑ y, coeff u (e.symm y) = u (fun _ => 1) :=
  (e.symm.sum_comp (coeff u)).trans (total u)

theorem partial_sum (u : Mass X) (e : X ≃ Y) (s : Finset Y) :
    ∑ y ∈ s, coeff u (e.symm y) = u (fun x => if e x ∈ s then 1 else 0) := by
  simpa [Function.comp_def,← sum_filter] using change u e (fun y => if y ∈ s then 1 else 0)

end Mass
end Competing.Memory
