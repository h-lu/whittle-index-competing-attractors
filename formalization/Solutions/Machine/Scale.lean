module
public import Solutions.Machine.Loop

/-! Polynomial bounds relative to a declared scale. The scale is
only for complexity analysis. Neither its value nor the size index
is supplied to the device unless computed from its input. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Function
namespace Competing.Calendar.Machine

structure Scale (I : Type) where
  base : I → ℕ
  two : ∀ i, 2 ≤ base i

instance {I} : CoeFun (Scale I) (fun _ => I → ℕ) := ⟨Scale.base⟩

variable {I J : Type} {p : Scale I} {a b : I → ℕ}

def Scale.pull (p : Scale I) (e : J → I) : Scale J := ⟨fun j => p (e j),fun j => p.two (e j)⟩

def Small (p : Scale I) (a : I → ℕ) := ∃ k : ℕ, ∀ i, a i ≤ p i ^ k

theorem Scale.pos (p : Scale I) (i) : 0 < p i := lt_of_lt_of_le (by decide) (p.two _)
theorem Scale.large (p : Scale I) (i) {k l : ℕ} (h : k ≤ l) : p i^k ≤ p i^l :=
  Nat.pow_le_pow_right (p.pos i) h

theorem Scale.small (p : Scale I) : Small p p := ⟨1,fun i => by rw [pow_one]⟩

namespace Small

theorem const (k : ℕ) : Small p (fun _ => k) :=
  ⟨k,fun i => (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_left (p.two i) k)⟩

theorem mono (ha : Small p a) (h : ∀ i, b i ≤ a i) : Small p b := by
  obtain ⟨k,hk⟩ := ha
  exact ⟨k,fun i => (h i).trans (hk i)⟩

theorem pull (ha : Small p a) (e : J → I) :
    Small (p.pull e) (fun j => a (e j)) := by
  obtain ⟨k,hk⟩ := ha
  exact ⟨k,fun j => hk _⟩

theorem mul (ha : Small p a) (hb : Small p b) : Small p (fun i => a i*b i) := by
  obtain ⟨k,hk⟩ := ha
  obtain ⟨l,hl⟩ := hb
  exact ⟨k+l,fun i => by rw [pow_add];exact Nat.mul_le_mul (hk i) (hl i)⟩

theorem add (ha : Small p a) (hb : Small p b) : Small p (fun i => a i+b i) := by
  obtain ⟨k,hk⟩ := ha
  obtain ⟨l,hl⟩ := hb
  refine ⟨max k l+1,fun i => ?_⟩
  have hx := (hk i).trans (p.large i (le_max_left k l))
  have hy := (hl i).trans (p.large i (le_max_right k l))
  rw [pow_succ]
  exact (Nat.add_le_add hx hy).trans (by rw [← mul_two];exact Nat.mul_le_mul_left _ (p.two i))

theorem inc (ha : Small p a) : Small p (fun i => a i+1) := ha.add (.const 1)

theorem pow (ha : Small p a) (k : ℕ) : Small p (fun i => a i^k) := by
  obtain ⟨l,hl⟩ := ha
  exact ⟨l*k,fun i => by rw [pow_mul];exact Nat.pow_le_pow_left (hl i) k⟩

theorem pack (ha : Small p a) (k : ℕ) :
    Small p (fun i => k*a i) := (const k).mul ha

end Small
end Competing.Calendar.Machine
