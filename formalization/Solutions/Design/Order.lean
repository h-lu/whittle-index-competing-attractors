module
public import Solutions.Design.Layout

/-! Noncircular parameter order through the permanent interchange.
These rational choices can independently be decreased further at
each stage. The probability and pulse restrictions are separate. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
namespace Competing.Calendar
variable {n : ℕ} {w δ κ ε : ℚ} {θ : Trim n}

def kmax (n : ℕ) (w : ℚ) :=
  min (tolerance n / 32) (allowance n w / 8)

def dmax (w κ : ℚ) := min (min (1/10000) (w/20)) κ

theorem kmax_pos (n) (hw : 0 < w) : 0 < kmax n w :=
  lt_min (div_pos (tolerance_pos n) (by norm_num)) (div_pos (allowance_pos n hw) (by norm_num))

theorem dmax_pos (hw : 0 < w) (hk : 0 < κ) : 0 < dmax w κ :=
  lt_min (lt_min (by norm_num) (by positivity)) hk

def reduce (x y : ℚ) := min x y / 2

theorem reduced {x y : ℚ} (hx : 0 < x) (hy : 0 < y) :
    0 < reduce x y ∧ reduce x y < x ∧ reduce x y < y := by
  unfold reduce;have := lt_min hx hy
  exact ⟨by positivity,by linarith [min_le_left x y],by linarith [min_le_right x y]⟩

namespace Layout
variable {P : Layout n}

structure Order (P : Layout n) (w κ δ : ℚ) : Prop where
  width : 0 < w
  thin : w < P.cap
  error : 0 < κ
  tight : κ < kmax n w
  delta : 0 < δ
  small : δ < dmax w κ

theorem pick (P : Layout n) {x y z : ℚ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    let w := reduce P.cap x
    let κ := reduce (kmax n w) y
    let δ := reduce (dmax w κ) z
    P.Order w κ δ ∧ w < x ∧ κ < y ∧ δ < z := by
  obtain ⟨hw,hw',hw''⟩ := reduced P.cap_pos hx
  obtain ⟨hk,hk',hk''⟩ := reduced (kmax_pos n hw) hy
  obtain ⟨hd,hd',hd''⟩ := reduced (dmax_pos hw hk) hz
  exact ⟨⟨hw,hw',hk,hk',hd,hd'⟩,hw'',hk'',hd''⟩

namespace Order
variable (h : P.Order w κ δ)
include h

theorem room : P.Room w δ :=
  ⟨h.width,h.thin,h.delta,(lt_min_iff.mp (lt_min_iff.mp h.small).1).1,
    (lt_min_iff.mp (lt_min_iff.mp h.small).1).2⟩

theorem near (e : ℝ) (he : e ≤ 2*(κ:ℝ)) :
    Stable (P.board w δ) e (precision n:ℝ) (count n) := by
  have ha : 4*δ + star n*w + 2*(2*κ) ≤ tolerance n := by
    linarith [h.room.modest,(lt_min_iff.mp h.tight).1,(lt_min_iff.mp h.small).2,
      tolerance_pos n]
  have hc := (Rat.cast_le (K := ℝ)).mpr ha
  push_cast at hc
  apply fixed
  change 4*(δ:ℝ) + (star n:ℝ)*w + 2*e ≤ _
  linarith

theorem narrow' (e : ℝ) (hz : 0 ≤ e) (he : e ≤ 2*(κ:ℝ)) :
    Narrow (P.board w δ) e (rounds w) := by
  refine narrow h.width hz h.delta.le ?_
  have ha : 2*δ + 2*κ ≤ allowance n w := by
    linarith [(lt_min_iff.mp h.tight).2,(lt_min_iff.mp h.small).2,h.error]
  have hc := (Rat.cast_le (K := ℝ)).mpr ha
  push_cast at hc
  change 2*(δ:ℝ)+e ≤ (allowance n w:ℝ)
  linarith

theorem assemble (hp : P.Valid) (he : Memory.Table.Slow (memory n) ε)
    (ht : (P.board w δ).table.perturb θ) :
    (P.board w δ).Built ε θ := ⟨h.room.ready hp,h.room.safe hp,he,ht⟩

theorem swap (hp : P.Valid) (he : Memory.Table.Slow (memory n) ε)
    (ht : (P.board w δ).table.perturb θ) (v : Values n) (T : SetUp n)
    (hq : ∀ q ∈ T.J.closed, 1/2 ≤ q ∧ q ≤ 1/2 + (ε:ℝ)*δ/20) :
    (((P.board w δ).apparatus ε θ).pack v T).swapLands := by
  have hk : 0 < (κ:ℝ) := Rat.cast_pos.mpr h.error
  exact (h.assemble hp he ht).lands (h.near 0 (by positivity)) v hq

end Order
end Layout
end Competing.Calendar
