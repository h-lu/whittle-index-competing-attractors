module
public import Solutions.OrbitCost.Scalar

/-! On each controller interval the unscaled passive cost is
affine with that controller's price as slope. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Competing.Memory
namespace Competing.Calendar.Board
variable {n : ℕ} {B : Board n} {i j : Pos n} {s t : ℝ}

def charge (B : Board n) (t : ℝ) :=
  ∑ i ∈ Iic (d0 (2*n)), clip (B.w i) (t-tail B.w i) * upper i

def In (B : Board n) (i : Pos n) (t : ℝ) :=
  tail B.w i ≤ t ∧ t ≤ tail B.w i + B.w i

theorem gate_in (B : Board n) (j : Fin n) (s : ℝ) :
    B.In (gate j) s ↔ (B.start j:ℝ) ≤ s ∧ s ≤ B.start j + (B.lam:ℝ) := by
  rw [In,show tail B.w (gate j) = _ from B.tail_gate j,w,B.width_gate]

theorem following (B : Board n) (j : Fin n) :
    tail B.w (nextFlat j) + B.w (nextFlat j) = B.start j := by
  have hh : Ioc (gate j) (d0 (2*n)) = insert (nextFlat j) (Ioc (nextFlat j) (d0 (2*n))) := by
    ext i
    simp only [mem_Ioc,mem_insert,gate,nextFlat,d0,Fin.ext_iff,Fin.lt_def,Fin.le_def];omega
  rw [← show tail B.w (gate j) = _ from B.tail_gate j,tail,tail,hh,sum_insert (by simp),add_comm]

namespace Valid
variable (h : B.Valid)
include h

theorem wpos (i) : 0 < B.w i := Rat.cast_pos.mpr (h.widths i)

theorem base_bound (i) : 0 ≤ tail B.w i := sum_nonneg fun _ _ => (h.wpos _).le

theorem order (hi : i < j) (hj : j ≤ d0 (2*n)) : tail B.w j + B.w j ≤ tail B.w i := by
  rw [tail,tail,add_comm,← sum_insert (by simp)]
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => (h.wpos _).le)
  intro k hk
  rcases mem_insert.mp hk with rfl|hl
  · exact mem_Ioc.mpr ⟨hi,hj⟩
  exact mem_Ioc.mpr ⟨hi.trans (mem_Ioc.mp hl).1,(mem_Ioc.mp hl).2⟩

theorem affine (hi : i ≤ d0 (2*n)) (hs : B.In i s) (ht : B.In i t) :
    B.charge t - B.charge s = (upper i:ℝ) * (t-s) := by
  rw [charge,charge,← sum_sub_distrib,sum_eq_single i]
  · simp only [clip,max_eq_left (sub_nonneg.mpr hs.1),max_eq_left (sub_nonneg.mpr ht.1),
      min_eq_right (show t-tail B.w i ≤ B.w i by linarith [ht.2]),
      min_eq_right (show s-tail B.w i ≤ B.w i by linarith [hs.2])]
    ring
  · intro j hj hne
    rcases lt_or_gt_of_ne hne with hl|hl
    · have hh := h.order hl hi
      rw [clip,clip,max_eq_right (show t-tail B.w j ≤ 0 by linarith [ht.2]),
        max_eq_right (show s-tail B.w j ≤ 0 by linarith [hs.2]),sub_self]
    have hh := h.order hl (mem_Iic.mp hj)
    have he (z) (hz : tail B.w i ≤ z) : clip (B.w j) (z-tail B.w j) = B.w j :=
      min_eq_left ((show B.w j ≤ z-tail B.w j by linarith).trans (le_max_left ..))
    rw [he _ hs.1,he _ ht.1,sub_self]
  exact fun he => (he (mem_Iic.mpr hi)).elim

theorem no_cost (ht : t ≤ 8) : B.charge t = 0 := by
  refine sum_eq_zero fun i hi => ?_
  rcases (mem_Iic.mp hi).eq_or_lt with rfl|hl
  · simp [upper]
  have hh := h.order hl le_rfl
  have hd : 8 ≤ B.w (d0 (2*n)) := by rw [w,width₀];exact_mod_cast h.enough
  rw [clip,max_eq_right (by linarith [h.base_bound (d0 (2*n))]),
    min_eq_right (h.wpos i).le,zero_mul]

theorem nonneg (t) : 0 ≤ B.charge t := by
  refine sum_nonneg fun i hi => mul_nonneg (le_min (h.wpos _).le (le_max_right ..)) ?_
  rcases (mem_Iic.mp hi).eq_or_lt with rfl|hl
  · simp [upper]
  exact Rat.cast_nonneg.mpr (zero_le_one.trans (upper_bounds hl).1)

end Valid
end Competing.Calendar.Board
