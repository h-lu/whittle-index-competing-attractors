module
public import Solutions.Costs.Modulus

/-! Rematch either margin by retaining all common mass in each row.
In each cell the cost in absolute mass is bounded by the change of that
row's margin. Transposing twice handles a simultaneous change of margins. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset
open scoped Classical
namespace Competing
variable {I J : Type*} [Fintype I] [Fintype J]
  {r r' : I → ℝ} {c c' : J → ℝ} {t : I → J → ℝ}

structure Coupled (r : I → ℝ) (c : J → ℝ) (t : I → J → ℝ) : Prop where
  pos : ∀ i j, 0 ≤ t i j
  row : ∀ i, ∑ j, t i j = r i
  col : ∀ j, ∑ i, t i j = c j

namespace Coupled

theorem transpose (h : Coupled r c t) : Coupled c r (fun j i => t i j) :=
  ⟨fun i j => h.pos j i,h.col,h.row⟩

theorem bound (h : Coupled r c t) (i) (j) : t i j ≤ r i :=
  (single_le_sum (f := t i) (fun k _ => h.pos i k) (mem_univ j)).trans_eq (h.row i)

theorem rpos (h : Coupled r c t) (i) : 0 ≤ r i :=
  (sum_nonneg fun j _ => h.pos i j).trans_eq (h.row i)

theorem total (h : Coupled r c t) : ∑ i, r i = ∑ j, c j := by
  simp only [← h.row,← h.col]
  exact sum_comm

theorem product (hr : ∀ i, 0 ≤ r i) (hc : ∀ j, 0 ≤ c j)
    (he : ∑ i, r i = ∑ j, c j) : ∃ t, Coupled r c t := by
  let m := ∑ i, r i
  have hm : 0 ≤ m := sum_nonneg fun i _ => hr _
  rcases hm.eq_or_lt with hz|hp
  · have hr' : ∀ i, r i = 0 := fun i => le_antisymm
      ((single_le_sum (f := r) (fun k _ => hr k) (mem_univ i)).trans_eq hz.symm) (hr i)
    have hc' : ∀ j, c j = 0 := fun j => le_antisymm
      ((single_le_sum (f := c) (fun k _ => hc k) (mem_univ j)).trans_eq (he.symm.trans hz.symm))
      (hc j)
    exact ⟨fun _ _ => 0,fun _ _ => le_rfl,by simp [hr'],by simp [hc']⟩
  refine ⟨fun i j => r i * c j / m,fun i j => div_nonneg (mul_nonneg (hr i) (hc j)) hm,
    fun i => ?_,fun j => ?_⟩
  · rw [← sum_div,← mul_sum,← he,mul_div_cancel_right₀ _ hp.ne']
  · rw [← sum_div,← sum_mul,mul_div_cancel_left₀ _ hp.ne']

theorem match_rows (h : Coupled r c t) (hr : ∀ i, 0 ≤ r' i) (he : ∑ i, r' i = ∑ i, r i) :
    ∃ u, Coupled r' c u ∧ ∀ i j, |t i j - u i j| ≤ |r i - r' i| := by
  let m := fun i => min (r i) (r' i)
  let b := fun i j => m i / r i * t i j
  have bm (i) : 0 ≤ m i := le_min (h.rpos i) (hr i)
  have hb (i j) : 0 ≤ b i j := mul_nonneg (div_nonneg (bm i) (h.rpos i)) (h.pos i j)
  have hl (i j) : b i j ≤ t i j := by
    have h1 : m i / r i ≤ 1 := div_le_one_of_le₀ (min_le_left ..) (h.rpos _)
    exact mul_le_of_le_one_left (h.pos _ _) h1
  have br (i) : ∑ j, b i j = m i := by
    unfold b
    rw [← mul_sum,h.row]
    by_cases hz : r i = 0
    · have : m i = 0 := le_antisymm ((min_le_left ..).trans_eq hz) (bm i)
      simp [this]
    · exact div_mul_cancel₀ _ hz
  let a := fun i => r' i - m i
  let d := fun j => c j - ∑ i, b i j
  have ha (i) : 0 ≤ a i := sub_nonneg.mpr (min_le_right ..)
  have hd (j) : 0 ≤ d j := sub_nonneg.mpr ((sum_le_sum fun i _ => hl i j).trans_eq (h.col _))
  have hs : ∑ i, a i = ∑ j, d j := by
    simp only [a,d,sum_sub_distrib,he,h.total]
    rw [sum_comm (f := fun j i => b i j)]
    simp_rw [br]
  obtain ⟨v,hv⟩ := product ha hd hs
  refine ⟨fun i j => b i j + v i j,
    ⟨fun i j => add_nonneg (hb i j) (hv.pos i j),?_,?_⟩,?_⟩
  · intro i
    rw [sum_add_distrib,br,hv.row]
    unfold a; ring
  · intro j
    rw [sum_add_distrib,hv.col]
    unfold d; ring
  · intro i j
    have ht : t i j - b i j ≤ r i - m i := by
      rw [← h.row i,← br i,← sum_sub_distrib]
      exact single_le_sum (f := fun j => t i j - b i j) (fun j _ =>
        sub_nonneg.mpr (hl i j)) (mem_univ _)
    have hh : v i j ≤ r' i - m i := hv.bound i j
    have h0 := hl i j
    have h1 := hv.pos i j
    unfold m at *
    rcases le_total (r i) (r' i) with hle|hle
    · rw [min_eq_left hle] at hh ht
      rw [abs_of_nonpos (sub_nonpos.mpr hle)]
      exact abs_le.mpr (by constructor <;> linarith)
    · rw [min_eq_right hle] at hh ht
      rw [abs_of_nonneg (sub_nonneg.mpr hle)]
      exact abs_le.mpr (by constructor <;> linarith)

theorem rematch (h : Coupled r c t) (hr : ∀ i, 0 ≤ r' i) (hc : ∀ j, 0 ≤ c' j)
    (he : ∑ i, r' i = ∑ i, r i) (he' : ∑ j, c' j = ∑ j, c j) :
    ∃ u, Coupled r' c' u ∧ ∀ i j, |t i j - u i j| ≤ |r i - r' i| + |c j - c' j| := by
  obtain ⟨w,hw,hw'⟩ := h.match_rows hr he
  obtain ⟨z,hz,hz'⟩ := hw.transpose.match_rows hc he'
  exact ⟨_,hz.transpose,fun i j => (abs_sub_le _ (w i j) _).trans
    (add_le_add (hw' i j) (hz' j i))⟩

end Coupled
end Competing
