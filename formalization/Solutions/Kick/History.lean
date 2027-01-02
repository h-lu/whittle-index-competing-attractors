module
public import Solutions.Kick.Trial

/-! One-marker histories of arbitrary length, without periodicity
or a lower bound on the marker values. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset
namespace Competing.Calendar.Kick
variable {n t u : ℕ} {v y : ℕ → ℝ} {B : Board n} {z : Label n} {d : Bool}

structure Single (n : ℕ) (v y : ℕ → ℝ) (t : ℕ) : Prop where
  marker : ∀ s < t, v s ≠ 0 → s ≡ 0 [MOD period n]
  slots : ∀ s < t, 81/10 ≤ y s → ∃ i : Fin n, s ≡ slot i.succ [MOD period n]

namespace Single
variable (h : Single n v y t)
include h

theorem prior (hu : u ≤ t) : Single n v y u :=
  ⟨fun s hs => h.marker s (hs.trans_le hu),fun s hs => h.slots s (hs.trans_le hu)⟩

theorem zero_mean (ht : span n ≤ t) (he : ¬ t ≡ 0 [MOD period n]) :
    mean n v t = 0 := by
  rw [mean,sum_eq_zero,zero_div]
  intro k hk
  have hp := back_parent ht hk
  exact of_not_not fun hn => he (hp.same.symm.trans (h.marker _ hp.lt hn))

theorem impulse (ht : span n ≤ t) (he : t ≡ slot z [MOD half n]) :
    Active z v t ∧ Slots z y t := by
  constructor
  · intro k hk
    have hh := shrink (h.marker _ (back_bounds t k ht).2.1 hk)
    have hs := (hh.symm.add_right (residue k)).trans ((reached (k := k) ht).reduce.symm.trans he)
    rwa [zero_add] at hs
  intro k hk
  obtain ⟨i,hi⟩ := h.slots _ (back_bounds t k ht).2.1 hk
  refine ⟨i,(shrink (hi.symm.add_right _)).trans ?_⟩
  rw [(back_bounds t k ht).2.2]
  exact he

theorem wire_zero (hb : B.Valid) (hs : B.Safe) (ht : span n ≤ t)
    (he : t ≡ lift n d + slot z [MOD period n]) (i : Fin n) {e : Bool} (hn : e ≠ d) :
    takeAt (B.gates y) t z e i = 0 := by
  let k := wire i (z,e)
  have hh : back t k + ticks k ≡ lift n d + slot z [MOD period n] :=
    (back_bounds t _ ht).2.2.symm ▸ he
  have hy : y (back t k) < 81/10 := by
    by_contra! hl
    obtain ⟨j,hj⟩ := h.slots _ (back_bounds t k ht).2.1 hl
    have hm := (hj.symm.add_right _).trans hh
    have hi := ((shrink hm).trans (shifted ..)).trans
      ((shrink (wire_shift i z e)).trans (shifted ..)).symm
    have ht' := (Nat.ModEq.rfl.add_right_cancel hi).eq_of_lt_of_lt (slot_lt _) (slot_lt _)
    have hp := (increasing _).injective ht'
    rw [hp] at hm
    have hr := Nat.ModEq.rfl.add_right_cancel ((wire_shift i z e).symm.trans hm)
    exact hn (lift_eq (hr.eq_of_lt_of_lt (lift_lt ..) (lift_lt ..)))
  exact read_zero (div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr (hy.le.trans (Board.bottom_bound hb hs i))) hb.lam.le)

theorem cross_pos (hb : B.Valid) (hs : B.Safe) (ht : span n ≤ t)
    (he : t ≡ half n + slot z [MOD period n]) : 0 ≤ B.passive y t := by
  have hh := (shrink he).trans (shifted z true)
  rw [hb.route hs (h.impulse ht hh).2,Board.received]
  refine mul_nonneg hb.lam.le (sum_nonneg fun i _ => ?_)
  rw [Fintype.sum_bool]
  change 0 ≤ _ * takeAt (B.gates y) t z true i + _ * takeAt (B.gates y) t z false i
  rw [h.wire_zero hb hs ht (d := true) (e := false) he i (by decide),mul_zero,add_zero]
  exact mul_nonneg (Rat.cast_nonneg.mpr (hs.cross ..)) (read_le _).1

end Single
end Competing.Calendar.Kick
