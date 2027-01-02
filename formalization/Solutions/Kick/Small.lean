module
public import Solutions.Kick.Ramp

/-! Additional rational restrictions on the first small parameter
only, before either the error tolerance or the drift is chosen. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
namespace Competing.Calendar.Kick
variable {n : ℕ} {P : Layout n} {w κ δ : ℚ}

def bound (P : Layout n) :=
  1 / (10000*(P.scale + (margin n (count n):ℚ) + 2))

theorem bound_pos (P : Layout n) : 0 < bound P := by
  have := P.scale_pos;unfold bound;positivity

structure Tuned (P : Layout n) (w κ δ : ℚ) : Prop extends P.Order w κ δ where
  narrow : w < bound P

namespace Tuned
variable (h : Tuned P w κ δ)
include h

theorem stable : Stable (P.board w δ) 0 (precision n:ℝ) (count n) :=
  h.near 0 (mul_nonneg (by norm_num) (Rat.cast_nonneg.mpr h.error.le))

theorem budget : (P.scale + (margin n (count n):ℝ) + 2) * w < 1/10000 := by
  have := P.scale_pos
  have hh : (P.scale + (margin n (count n):ℚ) + 2) * w < 1/10000 := by
    have hl := (lt_div_iff₀ (by positivity)).mp h.narrow
    linarith
  simpa using (Rat.cast_lt (K := ℝ)).mpr hh

theorem tiny : (w:ℝ) < 1/10000 := by
  have hh : 0 < (P.scale:ℝ) := Rat.cast_pos.mpr P.scale_pos
  linarith [h.budget,h.room.real,
    mul_nonneg hh.le h.room.real.le,
    mul_nonneg (Nat.cast_nonneg (α := ℝ) (margin n (count n))) h.room.real.le]

theorem cost : (P.segment w:ℝ) < 1/10000 := by
  rw [Layout.segment,Rat.cast_mul]
  linarith [h.budget,h.room.real,
    mul_nonneg (Nat.cast_nonneg (α := ℝ) (margin n (count n))) h.room.real.le]

theorem fall_small {t} (ht : t ≤ date n + 1 + margin n (count n)) :
    9/10 ≤ fall n w t := by
  have hh : 0 < (P.scale:ℝ) := Rat.cast_pos.mpr P.scale_pos
  have hl : ((t-edge n:ℕ):ℝ) ≤ 1 + (margin n (count n):ℝ) := by
    exact_mod_cast (show t-edge n ≤ 1+margin n (count n) by unfold edge;omega)
  unfold fall
  linarith [h.budget,h.room.real,mul_nonneg hh.le h.room.real.le,
    mul_le_mul_of_nonneg_right hl h.room.real.le]

end Tuned
end Competing.Calendar.Kick
