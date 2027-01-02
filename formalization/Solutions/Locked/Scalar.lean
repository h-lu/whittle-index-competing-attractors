module
public import Solutions.Locked.Cut

/-! The prescribed actions reproduce themselves through the true
scalar delay equation. All slots, the opposite marker and blanks
are covered for every budget in the full band. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
namespace Competing.Calendar
variable {n t : ℕ} {i j : Fin n} {x : Fin n → ℝ} {P : Layout n} {w δ : ℚ} {β : ℝ}

theorem slot_ne_zero (i : Fin n) : ¬ slot i.succ ≡ 0 [MOD period n] :=
  fun h => (slot_pos i).ne' (h.eq_of_lt_of_lt (period_lt _) (length_pos n))

theorem at_most (i : Fin n) : slot i.succ ≤ span n :=
  (period_lt _).le.trans (by unfold span;omega)

namespace Pattern
variable (h : Pattern P w δ β x)
include h

theorem near (he : t ≡ slot i.succ [MOD period n]) :
    |(P.board w δ).wave β x t - level i| ≤ (P.segment w:ℝ) :=
  h.spacing.inside h.valid h.bounds h.within he

theorem slot_range (he : t ≡ slot i.succ [MOD period n]) :
    (P.board w δ).wave β x t ∈ Set.Ioo (8:ℝ) 9 := h.spacing.position (h.near he)

theorem range (ht : ¬t ≡ 0 [MOD period n]) :
    (P.board w δ).wave β x t ∈ Set.Ioo (0:ℝ) 9 := by
  by_cases hh : ∃ i : Fin n, t ≡ slot i.succ [MOD period n]
  · obtain ⟨i,hi⟩ := hh
    exact ⟨by linarith [(h.slot_range hi).1],(h.slot_range hi).2⟩
  push Not at hh
  exact ⟨(h.elsewhere ht hh).1,by linarith [(h.elsewhere ht hh).2]⟩

theorem active (t) : read (-(P.board w δ).wave β x t) = full n t := by
  rw [full];split
  next he => rw [h.marker he];exact read_one (by linarith [h.spacing.lower,h.quota.1])
  next he => exact read_zero (by linarith [(h.range he).1])

theorem gates : (P.board w δ).gates ((P.board w δ).wave β x) = mask x := by
  funext t i
  rw [Board.gates]
  by_cases hh : ∃ j : Fin n, t ≡ slot j.succ [MOD period n]
  · obtain ⟨j,hj⟩ := hh
    rw [mask_own hj]
    split
    next he =>
      subst i; rw [Board.gate_read,h.direct hj];exact (h.own j).symm
    next he => exact h.spacing.other_gate (h.near hj) he
  push Not at hh
  have hz : mask x t i = 0 := of_not_not fun hn => (not_exists.mpr hh) (mask_source hn)
  rw [hz]
  apply read_zero
  refine div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ?_) h.spacing.real.le
  refine le_trans ?_ (h.okay.start_pos i)
  by_cases ht : t ≡ 0 [MOD period n]
  · rw [h.marker ht];linarith [h.spacing.lower,h.quota.1]
  linarith [(h.elsewhere ht hh).2]

theorem track (b : ℕ) :
    let B := P.board w δ
    Track B (full n) (B.wave β x) 0 b 1 β 0 := by
  refine ⟨h.okay,by norm_num,h.within,le_rfl,fun s _ _ => full_unit ..,
    fun s _ _ => ⟨1,by norm_num,(h.active s).symm⟩,?_⟩
  intro s hs _
  change |Board.residual _ _ _ _ _| ≤ _
  rw [Board.residual_zero _ h.gates (by omega),abs_zero]

end Pattern
end Competing.Calendar
