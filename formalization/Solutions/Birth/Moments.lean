module
public import Solutions.Birth.Single

/-! Conditional moment calculation from Appendix F. At most one
factor of a product can change. The off-diagonal perturbation is
exact and leaves every marginal unchanged. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset
open scoped Classical
namespace Competing.Memory.Birth
open Mass
variable {p : ℕ} {k l : Age p}

theorem adjustment_mean (t : Tilt p) (k) :
    flat (Word p) (adjustment t k) = 0 := by
  unfold adjustment
  rw [eval_sum _ _ (fun l w => t k l * spin l w)]
  exact sum_eq_zero fun i _ => by rw [eval_mul,spin_mean,mul_zero]

theorem adjustment_product (t : Tilt p) (k l) :
    flat (Word p) (fun w => adjustment t k w * spin l w) = t k l := by
  simp only [adjustment,sum_mul,mul_assoc]
  rw [eval_sum _ _ (fun j w => t k j * (spin j w * spin l w))]
  simp only [eval_mul,spin_pair,mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ,ite_true]

namespace Budget
variable {d : Field p} {t : Tilt p} (h : Budget d t)
include h

theorem first (k) : flat (Word p) (fun w => weight d t w k) = |d k| := by
  rw [show (fun w => weight d t w k) = fun w =>
      gate (d k) (w k) * (rate d k + adjustment t k w) from rfl,
    half k (d k) _ (fun w => by rw [h.stable]),eval_add,prob_const (flat_prob _),
    adjustment_mean,rate]
  ring

theorem mixed (he : k ≠ l) :
    flat (Word p) (fun w => weight d t w k * spin l w) = t k l / 2 := by
  simp only [weight,mul_assoc]
  rw [half k (d k) (fun w => (rate d k + adjustment t k w) * spin l w)
    (fun w => by rw [h.stable,spin_away he.symm])]
  simp only [add_mul,eval_add,eval_mul _ (rate d k),spin_mean,mul_zero,zero_add,adjustment_product]

theorem change (w : Word p) (k) :
    weight d t w k * (readBit k (turn k w) - readBit k w) = dir (d k) * weight d t w k := by
  rcases (h.bounds w k).1.eq_or_lt with he|he
  · rw [← he,zero_mul,mul_zero]
  rw [effect (h.supported w k he).2,mul_comm]

theorem read (w : Word p) (k) :
    single d t w (readBit k) = readBit k w + dir (d k) * weight d t w k := by
  rw [single_eval,sum_eq_single k _ (by simp),h.change]
  intro j _ hj
  simp [readBit,away hj.symm]

theorem marginal (k) : flat (Word p) (fun w => single d t w (readBit k)) = 1/2 + d k := by
  simp only [h.read,eval_add,eval_mul,bit_mean,h.first,dir_abs]

theorem joint : Valid (coupled (single d t)) (fair p) d :=
  coupled_valid h.valid h.follows_single h.marginal

theorem spin_change (w : Word p) (k) :
    weight d t w k * (spin k (turn k w) - spin k w) = 2*dir (d k)*weight d t w k := by
  unfold spin
  linarith [h.change w k]

theorem second (w : Word p) (he : k ≠ l) :
    single d t w (fun y => spin k y * spin l y) = spin k w * spin l w +
      (2*dir (d k) * (weight d t w k * spin l w) +
       2*dir (d l) * (weight d t w l * spin k w)) := by
  rw [single_eval]
  congr 1
  rw [← sum_subset (s₁ := {k,l}) (subset_univ _) (by
    intro i _ hi
    simp only [mem_insert,mem_singleton,not_or] at hi
    rw [spin_away (Ne.symm hi.1),spin_away (Ne.symm hi.2),sub_self,mul_zero]),
    sum_insert (by simpa using he),sum_singleton,spin_away he.symm,spin_away he]
  linarith [congrArg (· * spin l w) (h.spin_change w k),
    congrArg (· * spin k w) (h.spin_change w l)]

theorem product (he : k ≠ l) :
    push (coupled (single d t)) Prod.snd (fun w => spin k w * spin l w) =
      dir (d k) * t k l + dir (d l) * t l k := by
  rw [coupled_snd]
  simp only [h.second _ he,eval_add,spin_pair,ite_eq_right he,zero_add,
    eval_mul _ (2*dir (d k)),eval_mul _ (2*dir (d l)),h.mixed he,h.mixed he.symm]
  ring

theorem pair (he : k ≠ l) :
    push (coupled (single d t)) Prod.snd (fun w => (readBit k w-1/2) * (readBit l w-1/2)) =
      (dir (d k) * t k l + dir (d l) * t l k)/4 := by
  have e : (fun w => (readBit k w-1/2) * (readBit l w-1/2)) =
      (1/4:ℚ) • (fun w => spin k w * spin l w) := by
    ext w;simp only [Pi.smul_apply,smul_eq_mul,spin];ring
  rw [e,map_smul,h.product he,smul_eq_mul];ring

end Budget
end Competing.Memory.Birth
