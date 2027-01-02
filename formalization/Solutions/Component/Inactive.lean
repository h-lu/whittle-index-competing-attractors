module
public import Solutions.Component.Levels

/-! A positive gate reading can only have originated from a live
marker at a slot lag. The absent side of a pair has a zero row. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Competing.Memory Function
namespace Competing.Calendar
variable {n t s r j : ℕ} {P : Layout n} {w δ ε : ℚ} {θ : Trim n} {v : Values n} {q : ℝ}

namespace Scene
variable (R : Scene P w δ ε θ v q) {x u : Space n}


def Side (t : ℕ) := ∃ s, R.Live s ∧ t ≡ s [MOD half n]
theorem side (ht : R.Live t) : R.Side t := ⟨_,ht,Nat.ModEq.rfl⟩
theorem side_mod (ht : R.Side t) (he : s ≡ t [MOD half n]) : R.Side s := by
  obtain ⟨b,hb,hb'⟩ := ht
  exact ⟨b,hb,he.trans hb'⟩

theorem align_y (hx : x ∈ R.S) (he : t ≡ s [MOD period n]) :
    ∃ u ∈ R.S, R.Y u s = R.Y x t := by
  obtain ⟨u,hu,h⟩ := R.align hx he
  exact ⟨u,hu,by rw [Y,h];rfl⟩

theorem source (hx : x ∈ R.S) (hv : 81/10 ≤ R.Y x t) :
    ∃ s, R.Live s ∧ ∃ i : Fin n, t ≡ s+slot i.succ [MOD period n] := by
  obtain ⟨r,hr,hr'⟩ := lateDate n t (steady n)
  obtain ⟨z,hz,hy⟩ := R.align_y hx hr'.symm
  unfold steady margin at hr
  obtain ⟨k,i,hk,hv'⟩ := (R.track hz r).high R.tuned.stable (by omega) le_rfl (hv.trans_eq hy.symm)
  have he := reached (k := k) (show span n ≤ r by omega)
  rw [hk] at he
  exact ⟨_,R.live hz (t := back r k) (by linarith),i,hr'.symm.trans he⟩

theorem cutoff {i} (hv : R.G x t i ≠ 0) : 81/10 ≤ R.Y x t :=
  le_of_not_gt fun hl => hv (read_zero (div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr (hl.le.trans (Board.bottom_bound R.built.valid R.built.safe i))) R.built.valid.lam.le))

theorem own_zero (hx : x ∈ R.S) (ht : R.Side t) (hn : ¬ R.Live t) (i : Fin n) :
    R.Y x (t+slot i.succ) < 81/10 := by
  by_contra! h
  obtain ⟨s,hs,j,hj⟩ := R.source hx h
  obtain ⟨b,hb,hb'⟩ := ht
  have he := hb'.trans (R.paired hb hs)
  have hij := he.add_left_cancel (shrink hj)
  rw [hij.eq_of_lt_of_lt (slot_lt _) (slot_lt _)] at hj
  exact hn ((R.live_iff (Nat.ModEq.rfl.add_right_cancel hj)).mpr hs)

theorem dormant (hx : x ∈ R.S) (ht : R.Side t) (hn : ¬ R.Live t) : R.row x t = 0 := by
  funext i
  exact of_not_not fun h => (R.own_zero hx ht hn i).not_ge (R.cutoff (i := i) (t := t+slot i.succ) h)

end Scene
end Competing.Calendar
