module
public import Solutions.Birth.Bulk

/-! Conditional single-bit flips for the input controllers. The tilt
matrix may have any finite support within the explicit probability
budget. The diagonal vanishes so the test of eligibility does not bias it. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset
open scoped Classical
namespace Competing.Memory.Birth
open Mass
variable {p : ℕ}
abbrev Tilt (p : ℕ) := Age p → Age p → ℚ

def normRow (t : Tilt p) (k : Age p) := ∑ l, |t k l|
def adjustment (t : Tilt p) (k : Age p) (w : Word p) := ∑ l, t k l * spin l w
def weight (d : Field p) (t : Tilt p) (w : Word p) (k : Age p) :=
  gate (d k) (w k) * (rate d k + adjustment t k w)

structure Budget (d : Field p) (t : Tilt p) : Prop where
  diag : ∀ k, t k k = 0
  room : ∀ k, normRow t k ≤ rate d k
  total : ∑ k, (rate d k + normRow t k) ≤ 1

def single (d : Field p) (t : Tilt p) (w : Word p) : Mass (Word p) :=
  (1-∑ k, weight d t w k) • atom w + ∑ k, weight d t w k • atom (turn k w)

theorem single_eval (d : Field p) (t : Tilt p) (w : Word p) (f : Word p → ℚ) :
    single d t w f = f w + ∑ k, weight d t w k * (f (turn k w) - f w) := by
  simp only [single,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.sum_apply,atom_apply,
    smul_eq_mul,mul_sub,sum_sub_distrib,← sum_mul]
  ring

theorem adjustment_bd (t : Tilt p) (w : Word p) (k) : |adjustment t k w| ≤ normRow t k := by
  refine (abs_sum_le_sum_abs ..).trans_eq (sum_congr rfl fun l _ => ?_)
  rcases spin_sign l w with h|h <;> simp [h]

namespace Budget
variable {d : Field p} {t : Tilt p} (h : Budget d t)
include h

theorem bounds (w : Word p) (k) :
    0 ≤ weight d t w k ∧ weight d t w k ≤ rate d k + normRow t k := by
  have hh := abs_le.mp (adjustment_bd t w k)
  have hr : 0 ≤ rate d k := by unfold rate;positivity
  unfold weight gate
  split <;> constructor <;> linarith [h.room k]

theorem sum_le (w : Word p) : ∑ k, weight d t w k ≤ 1 :=
  (sum_le_sum fun k _ => (h.bounds w k).2).trans h.total

theorem valid (w : Word p) : prob (single d t w) := by
  constructor
  · intro f hf
    simp only [single,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.sum_apply,atom_apply,
      smul_eq_mul]
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr (h.sum_le _)) (hf _))
      (sum_nonneg fun i _ => mul_nonneg (h.bounds _ _).1 (hf _))
  simp [single_eval]

theorem supported (w : Word p) (k) (hw : 0 < weight d t w k) :
    d k ≠ 0 ∧ allowed (d k) (w k) := by
  constructor
  · intro he
    have hr : rate d k = 0 := by simp [rate,he]
    linarith [h.bounds w k,h.room k]
  by_contra he
  simp [weight,gate,he] at hw

theorem follows_single (w : Word p) : on (single d t w) fun y => follows d (w,y) := by
  intro y hy k hk
  have hne : y ≠ w := fun he => hk (congrFun he.symm _)
  have hz (l : Age p) (hl : l ≠ k) : flag y (turn l w) = 0 := by
    apply ite_eq_right
    intro he
    exact hk ((away hl.symm w).symm.trans (congrFun he.symm k))
  rw [coeff,single_eval,show flag y w = 0 from ite_eq_right hne,zero_add,
    sum_eq_single k (fun l _ hl => by rw [hz l hl,sub_zero,mul_zero])
      (by simp),sub_zero] at hy
  apply h.supported w k
  exact lt_of_not_ge fun hu => hy.not_ge (mul_nonpos_of_nonpos_of_nonneg hu (by
    unfold flag;split <;> norm_num))

theorem stable (w : Word p) (k) : adjustment t k (turn k w) = adjustment t k w := by
  refine sum_congr rfl fun l _ => ?_
  by_cases hl : l = k
  · rw [hl,h.diag,zero_mul,zero_mul]
  rw [spin_away hl]

end Budget
end Competing.Memory.Birth
