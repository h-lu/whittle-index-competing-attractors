module
public import Solutions.Memory.Mass

/-! Finite distributions on arbitrary observation types, including
paths with a deterministic continuation beyond a finite horizon. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Function
open scoped Classical
namespace Competing


structure Chance (X : Type) where
  E : (X → ℝ) → ℝ
  add : ∀ f g, E (fun x => f x + g x) = E f + E g
  mul : ∀ (a : ℝ) f, E (fun x => a * f x) = a * E f
  mono : ∀ {f g}, (∀ x, f x ≤ g x) → E f ≤ E g
  one : E (fun _ => 1) = 1
  finite : ∃ s : Finset X, ∀ f g, (∀ x ∈ s, f x = g x) → E f = E g

namespace Chance
variable {X Y Z I J : Type}

variable (μ : Chance X)

@[ext] theorem ext {μ ν : Chance X} (h : ∀ f, μ.E f = ν.E f) : μ = ν := by
  cases μ;cases ν;congr;exact funext h

theorem congr {f g : X → ℝ} (h : ∀ x, f x = g x) : μ.E f = μ.E g :=
  congrArg _ (funext h)

@[simp] theorem const (a : ℝ) : μ.E (fun _ => a) = a := by
  simpa only [mul_one,μ.one] using μ.mul a (fun _ => 1)

theorem right (f : X → ℝ) (a : ℝ) : μ.E (fun x => f x * a) = μ.E f * a := by
  simp only [mul_comm _ a,μ.mul]

theorem div (f : X → ℝ) (a : ℝ) : μ.E (fun x => f x / a) = μ.E f / a := by
  simp only [div_eq_mul_inv,μ.right]

theorem neg (f : X → ℝ) : μ.E (fun x => -f x) = -μ.E f := by
  simpa using μ.mul (-1) f

theorem sub (f g : X → ℝ) : μ.E (fun x => f x - g x) = μ.E f - μ.E g := by
  simp only [sub_eq_add_neg,μ.add,μ.neg]

theorem sum (s : Finset I) (f : X → I → ℝ) :
    μ.E (fun x => ∑ i ∈ s, f x i) = ∑ i ∈ s, μ.E (fun x => f x i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => simp only [sum_insert hi,μ.add,ih]

theorem upper {f : X → ℝ} {a : ℝ} (h : ∀ x, f x ≤ a) : μ.E f ≤ a :=
  (μ.mono h).trans_eq (μ.const a)

theorem lower {f : X → ℝ} {a : ℝ} (h : ∀ x, a ≤ f x) : a ≤ μ.E f :=
  (μ.const a).symm.trans_le (μ.mono h)

theorem norm (f : X → ℝ) : |μ.E f| ≤ μ.E (fun x => |f x|) :=
  abs_le'.mpr ⟨μ.mono fun _ => le_abs_self _, (μ.neg f).symm.trans_le
    (μ.mono fun _ => neg_le_abs _)⟩

def pm (x : X) := μ.E fun y => if y = x then 1 else 0
theorem nonneg (x : X) : 0 ≤ μ.pm x := μ.lower fun _ => by split <;> norm_num

theorem expansion {s : Finset X} (hs : ∀ f g, (∀ x ∈ s, f x = g x) → μ.E f = μ.E g)
    (f) : μ.E f = ∑ x ∈ s, μ.pm x * f x := by
  refine (hs f (fun x => ∑ y ∈ s, (if x = y then (1:ℝ) else 0) * f y)
    (fun x hx => by simp [hx])).trans ?_
  simp only [μ.sum,μ.right,pm]

theorem repr : ∃ s : Finset X, ∀ f, μ.E f = ∑ x ∈ s, μ.pm x * f x := by
  obtain ⟨s,h⟩ := μ.finite
  exact ⟨s,μ.expansion h⟩

theorem expand [Fintype X] (f) : μ.E f = ∑ x, μ.pm x * f x :=
  μ.expansion (fun _ _ h => μ.congr fun x => h x (mem_univ _)) f

theorem total [Fintype X] : ∑ x, μ.pm x = 1 := by
  simpa using (μ.expand _).symm.trans μ.one

theorem ae {f g : X → ℝ} (h : ∀ x, 0 < μ.pm x → f x ≤ g x) : μ.E f ≤ μ.E g := by
  obtain ⟨s,hs⟩ := μ.repr
  rw [hs,hs]
  refine sum_le_sum fun x _ => ?_
  rcases (μ.nonneg x).eq_or_lt with hx|hx
  · rw [← hx];simp
  exact mul_le_mul_of_nonneg_left (h x hx) hx.le

theorem swap (ν : Chance Y) (f : X → Y → ℝ) :
    μ.E (fun x => ν.E (f x)) = ν.E (fun y => μ.E (fun x => f x y)) := by
  obtain ⟨s,hs⟩ := μ.repr
  simp only [hs,ν.sum,ν.mul]

end Chance
end Competing
