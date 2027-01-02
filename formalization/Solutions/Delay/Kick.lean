module
public import Solutions.Delay.Permanent

/-! The one-date interchange replaces the C input by 1/5 on the
nominal controller profile. Extra passive mass at D₀ cancels exactly.
The strict action difference also holds away from the nominal profile. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset
open scoped Classical
namespace Competing.Memory
variable {m p : ℕ} {q : ℝ} {x : V (size m p)}

def kick (m p : ℕ) := swapRank (D₀ m p) (C₁ m p)

def room (q : ℝ) (x : V (size m p)) :=
  q ≤ scan m p x ∧ before x (D₀ m p) + x (C₁ m p) ≤ q

theorem kicked (h : room q x) :
    ranked (kick m p) q x (C₁ m p) = x (C₁ m p) := by
  rw [kick,swap_right (neighbors m p).1]
  exact min_eq_left (le_trans (le_sub_iff_add_le'.mpr h.2) (le_max_left ..))

theorem intervention (h : room q x) (hx : simplex x) :
    |ranked (kick m p) q x (C₁ m p) - Arm.allocation q x (C₁ m p)| = x (C₁ m p) := by
  have he : q ≤ before x (C₁ m p) := by rw [before_adj x (neighbors m p).1];exact h.1
  rw [kicked h,Arm.empty_of_le hx he,sub_zero,abs_of_nonneg (hx.1 _)]

theorem no_other {i : Ctrl m} (hi : i ≠ d0 m) (hj : i ≠ c1 m) :
    byRank (kick m p) q x i = usage q x i := by
  have ha : place m p i ≠ D₀ m p := (place_inj m p).ne hi
  have hb : place m p i ≠ C₁ m p := (place_inj m p).ne hj
  simp only [byRank,kick,usage,opposite,swap_else (neighbors m p).1 ha hb]

namespace Hardware
variable {A : Hardware m p}

def command (A : Hardware m p) (y v : ℝ) := fun i => (A.ε:ℝ) * A.inputs y v i

theorem command_read (A : Hardware m p) (y v k) :
    A.reading k (A.command y v) = (A.ε:ℝ) * (A.φ k v + A.ψ k y) := by
  rw [← A.at_values,reading,reading,mul_sum]
  exact sum_congr rfl fun i _ => mul_assoc _ _ _

namespace Legal
variable (h : A.Legal)
include h

theorem has_room (hp : A.Preset x) (hy : 0 ≤ A.y q x)
    (hu : A.y q x + 1/5 ≤ A.w (d0 m)) : room q x := by
  have hc := h.cutoff q (x := x)
  have he := h.eps_real
  have hd : x (D₀ m p) = (A.ε:ℝ) * A.w (d0 m) := hp _
  have hf : x (C₁ m p) = (A.ε:ℝ) * (1/5) := by
    change x (place m p (c1 m)) = _
    rw [hp,h.one];push_cast;rfl
  refine ⟨by linarith [mul_nonneg he.le hy],?_⟩
  rw [scan_eq,Competing.through_eq] at hc
  linarith [mul_le_mul_of_nonneg_left hu he.le]

theorem kick_amount (hx : Competing.simplex x) (hp : A.Preset x) (hr : room q x)
    {i : Ctrl m} (hi : i ≠ d0 m) :
    byRank (kick m p) q x i = A.command (A.y q x) (1/5) i := by
  by_cases he : i = c1 m
  · subst i
    have ht : x (C₁ m p) = (A.ε:ℝ) * A.width (c1 m) := hp _
    simp only [byRank,opposite,ref_one,Bool.false_eq_true,↓reduceIte]
    change ranked _ _ _ (C₁ m p) = _
    rw [kicked hr,ht]
    norm_num [command,inputs,parts,Hardware.w,h.one,clip]
  rw [no_other hi he,h.amount_eq q hx hp,command,inputs]
  by_cases hd : ref i = true
  · rw [ite_eq_left hd]
  have hi' := (ref_iff.mp (Bool.eq_false_iff.mpr hd)).resolve_left he
  subst i
  have hy := (mul_nonneg_iff_of_pos_left h.eps_real).mp
    ((sub_nonneg.mpr hr.1).trans_eq (h.cutoff q (x := x)).symm)
  simp only [parts,two_ne_one,ref_two,Bool.false_eq_true,↓reduceIte,neg_neg,Hardware.w,
    h.one,h.two,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat]
  rw [clip,clip,max_eq_right (by linarith),sub_self,max_self]

theorem kick_mean (v : QVec (size m p)) (hx : Competing.simplex x) (hp : A.Preset x)
    (hr : room q x) :
    (A.arm v).real.rankedMean (kick m p) q x =
      h.Q.forward x + A.impact 0 (A.command (A.y q x) (1/5)) := by
  rw [h.ranked_mean]
  refine congrArg _ (sum_congr rfl fun i _ => ?_)
  by_cases hi : i = d0 m
  · rw [hi,h.neutral_impulse,smul_zero,smul_zero]
  rw [h.kick_amount hx hp hr hi]

theorem regular_mean (v : QVec (size m p)) (hx : Competing.simplex x) (hp : A.Preset x)
    (q : ℝ) : (A.arm v).real.fluid q x = h.Q.forward x +
    A.impact 0 (A.command (A.y q x) (clip 1 (-A.y q x))) := by
  rw [h.fluid]
  congr 2
  funext i
  rw [h.amount_eq q hx hp,command,inputs]
  split
  · rfl
  next he =>
    rcases ref_iff.mp (Bool.eq_false_iff.mpr he) with rfl|rfl <;>
      simp only [parts,ref_one,ref_two,Bool.false_eq_true,two_ne_one,↓reduceIte,sub_zero,neg_neg,
        Hardware.w,h.one,h.two,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,(clip_one _).1,(clip_one _).2]

end Legal
end Hardware
end Competing.Memory
