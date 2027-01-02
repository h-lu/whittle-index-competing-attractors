module
public import Solutions.Locked.Wave

/-! The smallness margins locate every slot between its immediate
neighbors, in an interval of width independent of the quota. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset
namespace Competing.Calendar
variable {n t : ℕ} {i j : Fin n} {x : Fin n → ℝ} {P : Layout n} {w δ : ℚ} {β : ℝ}

namespace Layout.Room
variable (h : P.Room w δ)
include h

theorem real : 0 < (w:ℝ) := Rat.cast_pos.mpr h.pos

theorem lower : 0 < (δ:ℝ) := Rat.cast_pos.mpr h.delta

theorem rate' : (δ:ℝ) < w/20 := by simpa using (Rat.cast_lt (K := ℝ)).mpr h.rate

theorem span_le : (P.segment w:ℝ) ≤ 1/20 := by
  have he : P.segment w ≤ 1/20 := by linarith [h.separation,gap_max n]
  simpa using (Rat.cast_le (K := ℝ)).mpr he

theorem width' : (2*(star n:ℝ)+100)*w ≤ (P.segment w:ℝ) := by
  simpa [segment] using (Rat.cast_le (K := ℝ)).mpr (mul_le_mul_of_nonneg_right P.scale_ge h.pos.le)

theorem budget : (star n:ℝ)*w ≤ 1/20 := by
  linarith [h.width',h.span_le,h.real]

theorem inside (hv : P.Valid) (hx : ∀ i, x i ∈ Set.Icc (0:ℝ) 1)
    (hq : |β| ≤ (δ:ℝ)/20) (he : t ≡ slot i.succ [MOD period n]) :
    |(P.board w δ).wave β x t - level i| ≤ (P.segment w:ℝ) := by
  let B := P.board w δ
  have ha := (h.ready hv).adjust β hx le_add_self (later n t)
  rw [Board.base_direct _ β le_add_self ((later n t).trans he)] at ha
  change |B.wave β x t - ((δ:ℝ) - β +
    ((level i:ℝ)+(if P.ext i then 12*w else 0 : ℚ)))| ≤ (star n:ℝ)*w at ha
  rw [apply_ite Rat.cast] at ha
  push_cast at ha
  have hs := mul_nonneg (show (0:ℝ) ≤ star n from Rat.cast_nonneg.mpr (star_nonneg n)) h.real.le
  have hb := abs_le.mp hq
  change |B.wave β x t - level i| ≤ _
  rw [abs_le]
  split_ifs at ha <;> constructor <;>
    linarith [(abs_le.mp ha).1,(abs_le.mp ha).2,h.width',h.lower,h.rate',h.real]

theorem loc (i) :
    |((P.board w δ).start i:ℝ) - level i| + 2*w ≤ (P.segment w:ℝ) := by
  simpa using (Rat.cast_le (K := ℝ)).mpr (h.start i)

theorem gap' (hi : i < j) : (level j:ℝ) + 5*P.segment w < level i := by
  simpa using (Rat.cast_lt (K := ℝ)).mpr
    (show level j + 5*P.segment w < level i by linarith [level_gap hi,h.separation])

theorem higher (hi : i < j) {y : ℝ} (hy : |y - level j| ≤ (P.segment w:ℝ)) :
    y < ((P.board w δ).start i:ℝ) := by
  linarith [h.loc i,(abs_le.mp hy).2,h.gap' hi,neg_le_abs (((P.board w δ).start i:ℝ)-level i),
    h.real,abs_nonneg (y-(level j:ℝ))]

theorem lower_full (hi : i < j) {y : ℝ} (hy : |y - level i| ≤ (P.segment w:ℝ)) :
    ((P.board w δ).start j:ℝ) + w < y := by
  linarith [h.loc j,(abs_le.mp hy).1,h.gap' hi,le_abs_self (((P.board w δ).start j:ℝ)-level j),
    h.real,abs_nonneg (y-(level i:ℝ))]

theorem position {y : ℝ} (hy : |y - level i| ≤ (P.segment w:ℝ)) :
    y ∈ Set.Ioo (8:ℝ) 9 := by
  have h₁ := (Rat.cast_lt (K := ℝ)).mpr (level_bounds i).1
  have h₂ := (Rat.cast_lt (K := ℝ)).mpr (level_bounds i).2
  push_cast at h₁ h₂
  constructor <;> linarith [(abs_le.mp hy).1,(abs_le.mp hy).2,h.span_le]

theorem other_gate {y : ℝ} (hy : |y - level i| ≤ (P.segment w:ℝ)) (hne : j ≠ i) :
    (P.board w δ).z j y = if i < j then 1 else 0 := by
  split
  next hj =>
    apply read_one
    change 1 ≤ (_ / (w:ℝ))
    rw [le_div_iff₀ h.real]
    linarith [h.lower_full hj hy]
  next hj =>
    apply read_zero
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr
      (h.higher (lt_of_le_of_ne (le_of_not_gt hj) hne) hy).le) h.real.le

end Layout.Room
end Competing.Calendar
