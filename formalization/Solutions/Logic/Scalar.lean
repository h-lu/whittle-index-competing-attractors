module
public import Solutions.Logic.Locked

/-! The one-coordinate strict barrier, specialized to affine
updates with clipping. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Function
open scoped Classical
namespace Competing.Calendar.Logic
variable {Y : Type} [Fintype Y]

open Gate
variable {d : ℕ} {f : V d → V d} {S : Set (V d)} {U : Table Y} {m : ℝ} {z : V d → Row Y}
  {x u : V d}

theorem read_of_fixed {a b v : ℝ} (ha : 1 < a) (he : read (a*v+b) = v) :
    v = 0 ∨ v = -b/(a-1) ∨ v = 1 := by
  have hv := read_le (a*v+b)
  rw [he] at hv
  rcases hv.1.eq_or_lt with h|h
  · exact Or.inl h.symm
  rcases hv.2.eq_or_lt with h'|h'
  · exact Or.inr (Or.inr h')
  have hh := read_open (h.trans_eq he.symm) (he.trans_lt h')
  exact Or.inr (Or.inl ((eq_div_iff (by linarith)).mpr (by linarith)))

theorem read_mono : Monotone read := fun _ _ h => min_le_min le_rfl (max_le_max h le_rfl)

theorem fixed_scalar {g : V d → ℝ} {a b : ℝ} (H : Component f S) (hg : Continuous g)
    (ha : 1 < a) (he : ∀ x ∈ S, g (f x) = read (a*g x+b)) :
    ∃ v, (v = 0 ∨ v = -b/(a-1) ∨ v = 1) ∧ read (a*v+b) = v ∧ ∀ x ∈ S, g x = v := by
  have hf : {u | read (a*u+b) = u}.Finite := by
    refine (show ({0,-b/(a-1),1} : Set ℝ).Finite by simp).subset fun v hv => ?_
    simpa only [Set.mem_insert_iff,Set.mem_singleton_iff] using read_of_fixed ha hv
  obtain ⟨v,hv,hz⟩ := H.scalar (F := fun u => read (a*u+b)) hg he
    (fun _ _ h => read_mono (add_le_add_left (mul_le_mul_of_nonneg_left h (by linarith)) _)) hf
  exact ⟨v,read_of_fixed ha hv,hv,hz⟩

theorem halves {g : V d → ℝ} (H : Component f S) (hg : Continuous g)
    (hu : ∀ x ∈ S, |g (f x)| ≤ |g x|/2) :
    ∀ x ∈ S, g x = 0 := by
  obtain ⟨x,hx,hmax⟩ := H.compact.exists_isMaxOn H.nonempty hg.abs.continuousOn
  obtain ⟨u,hu',rfl⟩ := H.onto hx
  intro y hy
  have h1 : |g y| ≤ |g (f u)| := hmax hy
  have h2 : |g u| ≤ |g (f u)| := hmax hu'
  exact abs_nonpos_iff.mp (by linarith only [h1,h2,hu u hu'])

structure Flow (U : Table Y) (m : ℝ) (f : V d → V d) (S : Set (V d)) (z : V d → Row Y) : Prop where
  H : Component f S
  unit : ∀ x ∈ S, ∀ b, z x b ∈ Set.Icc (0:ℝ) 1
  cont : ∀ b, Continuous fun x => z x b
  update : ∀ x ∈ S, ∃ y, ∀ b, b ≠ input → z (f x) b = read (U.eqn (z x) y m b)
  limit : ∀ x ∈ S, z x alarm < 6/10

namespace Flow
variable (h : Flow U m f S z)
include h

theorem apply (hx : x ∈ S) {b} (hb : b ≠ (input : Gate Y)) :
    ∃ y, z (f x) b = read (U.eqn (z x) y m b) := by
  obtain ⟨y,hy⟩ := h.update x hx
  exact ⟨y,hy b hb⟩

theorem force {b : Gate Y} {v : ℝ} (hb : b ≠ input)
    (he : ∀ x ∈ S, ∀ y, read (U.eqn (z x) y m b) = v) : ∀ x ∈ S, z x b = v := by
  intro x hx
  obtain ⟨u,hu,rfl⟩ := h.H.onto hx
  obtain ⟨y,hy⟩ := h.apply hu hb
  exact hy.trans (he u hu y)

theorem nonneg (hx : x ∈ S) (b) : 0 ≤ z x b := (h.unit x hx b).1
theorem cap (hx : x ∈ S) (b) : z x b ≤ 1 := (h.unit x hx b).2

end Flow
end Competing.Calendar.Logic
