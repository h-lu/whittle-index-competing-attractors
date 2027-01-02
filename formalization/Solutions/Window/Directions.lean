module
public import Solutions.Window.Parents

/-! The only weak direction between different marker pairs is a
shift by an opposite slot. The reverse direction is always strong. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset
namespace Competing.Calendar
variable {n s t u a b : ℕ}

def weak (n t u : ℕ) :=
  ∃ j : Fin n, t ≡ u + (half n + slot j.succ) [MOD period n]

def strong (n t u : ℕ) :=
  ¬ t ≡ u [MOD half n] ∧ ¬ weak n t u

theorem shrink (he : t ≡ u [MOD period n]) : t ≡ u [MOD half n] :=
  he.of_mul_left 2

theorem weak_mod (hw : weak n t u) :
    ∃ j : Fin n, t ≡ u + slot j.succ [MOD half n] := by
  obtain ⟨j,hj⟩ := hw
  refine ⟨j,(shrink hj).trans ?_⟩
  exact ((Nat.modEq_zero_iff_dvd.mpr (dvd_refl (half n))).add_right _ |>.add_left _).trans
    (by rw [zero_add])

theorem weak_reverse (hw : weak n t u) : ¬weak n u t := by
  intro hv
  obtain ⟨i,hi⟩ := weak_mod hw
  obtain ⟨j,hj⟩ := weak_mod hv
  have hh := hj.trans (hi.add_right _)
  rw [add_assoc] at hh
  have h : slot i.succ + slot j.succ ≡ 0 [MOD half n] :=
    Nat.ModEq.rfl.add_left_cancel (a := u) (by rw [add_zero];exact hh.symm)
  have ht := h.eq_of_lt_of_lt (sum_dim ..) (half_pos _)
  have := slot_pos i;omega

theorem orientation (h : ¬ t ≡ u [MOD half n]) : strong n t u ∨ strong n u t := by
  by_cases hw : weak n t u
  · exact Or.inr ⟨fun he => h he.symm,weak_reverse hw⟩
  exact Or.inl ⟨h,hw⟩

theorem strong.of_mod (h : strong n t u) (hs : a ≡ t [MOD period n])
    (hu : b ≡ u [MOD period n]) : strong n a b := by
  refine ⟨fun he => h.1 (((shrink hs).symm.trans he).trans (shrink hu)),?_⟩
  rintro ⟨j,hj⟩
  exact h.2 ⟨j,(hs.symm.trans hj).trans (hu.add_right _)⟩

def reaches (n t u r : ℕ) := t ≡ u + r [MOD period n]

theorem reached {k : Step n} (ht : span n ≤ t) :
    reaches n t (back t k) (residue k) := by
  unfold reaches
  conv_lhs => rw [← (back_bounds t k ht).2.2]
  exact (Nat.mod_modEq ..).symm.add_left _

theorem reaches.change {r} (h : reaches n t u r)
    (ht : a ≡ t [MOD period n]) (hu : b ≡ u [MOD period n]) :
    reaches n a b r := (ht.trans h).trans (hu.symm.add_right _)

theorem reaches.reduce {r} (h : reaches n t u r) :
    t ≡ u + r [MOD half n] := shrink h

theorem reaches.res {r} (h : reaches n t u r) (hr : r < period n) {k : Step n}
    (ht : span n ≤ t) (hu : back t k ≡ u [MOD period n]) : residue k = r := by
  have he := (reached (k := k) ht).change Nat.ModEq.rfl hu.symm
  exact (Nat.ModEq.rfl.add_left_cancel (show u + residue k ≡ u+r [MOD period n] from
    (Nat.ModEq.symm he).trans h)).eq_of_lt_of_lt (Nat.mod_lt _ (length_pos n)) hr

theorem mode_cases (n r : ℕ) :
    r = 0 ∨ r = half n ∨ (∃ j : Fin n, r = slot j.succ) ∨
      (∃ j : Fin n, r = half n + slot j.succ) ∨ mode n r = .other := by
  by_cases hz : r = 0
  · exact Or.inl hz
  right
  by_cases hh : r = half n
  · exact Or.inl hh
  right
  rw [mode,ite_eq_right hz,ite_eq_right hh]
  split
  · cases he : findSlot n r
    · exact Or.inr (Or.inr rfl)
    next j => exact Or.inl ⟨j,(find_iff.mp he).symm⟩
  next h =>
    cases he : findSlot n (r-half n)
    · exact Or.inr (Or.inr rfl)
    next j => exact Or.inr (Or.inl ⟨j,by have := find_iff.mp he;omega⟩)

theorem strong.lag_kind {k : Step n} (h : strong n t u) (hk : reaches n t u (residue k)) :
    (∃ j : Fin n, residue k = slot j.succ) ∨ mode n (residue k) = .other := by
  rcases mode_cases n (residue k) with hz|hh|hd|⟨j,hj⟩|ho
  · rw [hz] at hk
    exact (h.1 (by simpa using hk.reduce)).elim
  · rw [hh] at hk
    exact (h.1 (hk.reduce.trans (by simp [Nat.ModEq]))).elim
  · exact Or.inl hd
  · exact (h.2 ⟨j,hj ▸ hk⟩).elim
  exact Or.inr ho

theorem window_step (ht : span n ≤ t) (hu : t-span n ≤ u) (hv : u < t) :
    ∃ k : Step n, back t k = u := by
  have hh := span_eq n
  exact ⟨⟨t-u-1,by omega⟩,by simp only [back,ticks];omega⟩

end Competing.Calendar
