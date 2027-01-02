module
public import Solutions.Locked.Base

/-! Prescribed passive readings for one periodic marker. At slot j,
every controller below j is passed and every one above j is untouched.
This specifies even the unintended inputs delivered to blanks. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset
namespace Competing.Calendar
variable {n t : ℕ} {i j : Fin n} {z : Label n} {d e : Bool}
  {x : Fin n → ℝ} {k : Step n} {B : Board n}

def mask (x : Fin n → ℝ) (t : ℕ) (i) :=
  match findSlot n (t % period n) with
  | none => 0
  | some j => if i = j then x i else if j < i then 1 else 0

theorem mask_cyclic (x : Fin n → ℝ) : cyclic n (mask x) := by
  intro t u he
  funext i;unfold mask; rw [show t%period n = u%period n from he]

theorem mask_bounds (hx : ∀ i, x i ∈ Set.Icc (0:ℝ) 1) (t i) :
    mask x t i ∈ Set.Icc (0:ℝ) 1 := by
  rw [mask];split
  · norm_num
  split_ifs
  · exact hx i
  all_goals norm_num

theorem mask_own (he : t ≡ slot j.succ [MOD period n]) :
    mask x t i = if i = j then x i else if j < i then 1 else 0 := by
  rw [mask,show t%period n = slot j.succ from Eq.trans he (Nat.mod_eq_of_lt (period_lt _)),found]

theorem mask_source (hx : mask x t i ≠ 0) :
    ∃ j : Fin n, t ≡ slot j.succ [MOD period n] := by
  rw [mask] at hx
  split at hx
  · contradiction
  next j he =>
    refine ⟨j,?_⟩
    rw [find_iff.mp he]; exact (Nat.mod_modEq ..).symm

theorem shifted (z : Label n) (d) :
    lift n d + slot z ≡ slot z [MOD half n] := by
  cases d <;> simp [lift,Nat.ModEq]

theorem mask_route (x : Fin n → ℝ) (ht : span n ≤ t)
    (he : t ≡ lift n d + slot z [MOD period n]) : Sources z (mask x) t := by
  intro k i hi
  obtain ⟨j,hj⟩ := mask_source hi
  have hm : back t k + ticks k ≡ lift n d + slot z [MOD period n] :=
    (back_bounds t k ht).2.2.symm ▸ he
  exact ⟨j,(shrink (hj.symm.add_right _ |>.trans hm)).trans (shifted ..)⟩

theorem wire_shift (i : Fin n) (z : Label n) (d) :
    slot i.succ + ticks (wire i (z,d)) ≡ lift n d + slot z [MOD period n] := by
  rw [wire,edge_ticks,shift,add_assoc]
  simp [Nat.ModEq]

theorem mask_sent (x : Fin n → ℝ) (ht : span n ≤ t)
    (he : t ≡ lift n d + slot z [MOD period n]) (i) (e) :
    takeAt (mask x) t z e i = if e = d then x i else 0 := by
  have hh : back t (wire i (z,e)) + ticks (wire i (z,e)) ≡ lift n d + slot z [MOD period n] :=
    (back_bounds t _ ht).2.2.symm ▸ he
  rw [takeAt]
  split
  next hed =>
    subst e
    have hb := Nat.ModEq.rfl.add_right_cancel (hh.trans (wire_shift i z d).symm)
    rw [mask_own hb,ite_eq_left rfl]
  next hed =>
    apply of_not_not
    intro hn
    obtain ⟨j,hj⟩ := mask_source hn
    have hm := (hj.symm.add_right _).trans hh
    have hi := ((shrink hm).trans (shifted ..)).trans
      ((shrink (wire_shift i z e)).trans (shifted ..)).symm
    have ht' := (Nat.ModEq.rfl.add_right_cancel hi).eq_of_lt_of_lt (slot_lt _) (slot_lt _)
    have hp := (increasing _).injective ht'
    rw [hp] at hm
    have hr := Nat.ModEq.rfl.add_right_cancel ((wire_shift i z e).symm.trans hm)
    exact hed (lift_eq (hr.eq_of_lt_of_lt (lift_lt ..) (lift_lt ..)))

theorem Board.Valid.mask_eq (h : B.Valid) (x : Fin n → ℝ) (ht : span n ≤ t)
    (he : t ≡ lift n d + slot z [MOD period n]) :
    B.emitted (mask x) t = ∑ i, (B.W i (z,d):ℝ)*x i := by
  rw [h.receive (mask_route x ht he),received]
  refine sum_congr rfl fun i _ => ?_
  change ∑ e, (B.W i (z,e):ℝ)*takeAt (mask x) t z e i = _
  simp only [mask_sent x ht he,mul_ite,mul_zero,sum_ite_eq',mem_univ,ite_true]

end Competing.Calendar
