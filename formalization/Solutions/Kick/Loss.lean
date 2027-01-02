module
public import Solutions.Kick.History

/-! At a non-marker date every nonzero summand in the inhibition
comes from the single corresponding residue, with exactly 2,000
lags. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset
namespace Competing.Calendar.Kick
variable {n t r : ℕ} {v y : ℕ → ℝ} {B : Board n} {i : Fin n}

def Warm (n : ℕ) (v : ℕ → ℝ) (t : ℕ) :=
  ∀ s < t, s ≡ 0 [MOD period n] → 9/10 ≤ v s

namespace Single
variable (h : Single n v y t) (ht : span n ≤ t)
include h ht

theorem off_loss (B : Board n) (he : t ≡ r [MOD period n]) (hl : 0 < r) (hr : r < period n)
    (f : Step n → ℝ)
    (hv : ∀ k : Step n, residue k = r → B.φ k (v (back t k)) = f k/2000) :
    B.loss v t = (∑ k : Step n, if residue k = r then f k else 0)/2000 := by
  rw [Board.loss,sum_div]
  refine sum_congr rfl fun k _ => ?_
  split
  next hk => rw [B.damp_positive (show 0 < residue k by omega),hv k hk]
  next hk =>
    have hz : v (back t k) = 0 :=
      of_not_not fun hn => hk (back_equiv ht hr (h.marker _ (back_bounds t k ht).2.1 hn) he)
    rw [hz,zero_off,zero_div]

theorem weak_loss (hb : B.Valid) (he : t ≡ half n + slot i.succ [MOD period n]) :
    B.loss v t ≤ B.η := by
  have hv := h.off_loss ht B he (weak_pos i) (weak_lt i)
    (fun k => (B.η:ℝ) * read (v (back t k))) fun k hk => B.c_weak hk _
  rw [hv,← sum_filter]
  have hu := sum_le_sum (s := univ.filter fun k : Step n => residue k = half n + slot i.succ)
    fun k _ => mul_le_of_le_one_right hb.eta.1.le (read_le (v (back t k))).2
  rw [sum_const,nsmul_eq_mul,residue_count n _ (weak_lt i) (weak_pos i)] at hu
  push_cast at hu;linarith

theorem blank_loss (hb : Trial B v y) (he : t ≡ r [MOD period n]) (hr : r < period n)
    (ho : mode n r = .other) (hw : Warm n v t) : B.loss v t ∈ Set.Icc (3:ℝ) 4 := by
  have hl : 0 < r := Nat.pos_of_ne_zero (by intro hz;rw [hz,mode_marker] at ho;contradiction)
  have hv := h.off_loss ht B he hl hr (fun k => 4*v (back t k)) (by
    intro k hk;rw [B.c_blank (by rw [hk,ho]),read_of_mem (hb.unit _)];ring)
  rw [hv]
  apply avg_bounds hl hr (v := fun t => 4*v t)
  intro k hk
  constructor <;> linarith [(hb.unit (back t k)).2,
    hw _ (back_bounds t k ht).2.1 (prev_marker ht hk he)]

omit h in
theorem hot (he : t ≡ slot i.succ [MOD period n]) (hw : Warm n v t) :
    heat i v t = 1 := heat_full fun k hk => by
  linarith [hw _ (back_bounds t k ht).2.1 (prev_marker ht hk he)]

theorem main_loss (hb : B.Valid) (he : t ≡ slot i.succ [MOD period n]) (hw : Warm n v t) :
    8 < B.loss v t := by
  rw [(h.impulse ht (shrink he)).1.slot_loss B,hot ht he hw,mul_one]
  have hu : external i v t ∈ Set.Icc (0:ℝ) 1 :=
    avg_bounds (slot_pos i) (period_lt _) fun k _ => read_le _
  have hx : (0:ℚ) ≤ if B.ext i then 12*B.lam else 0 := by
    split
    · exact mul_nonneg (by norm_num) hb.small.width.le
    exact le_rfl
  linarith [(hb.levels i).1,mul_nonneg (Rat.cast_nonneg (K := ℝ) |>.mpr hx) hu.1,
    mul_nonneg hb.eta.1.le (faint_unit i v t).1]

end Single
end Competing.Calendar.Kick
