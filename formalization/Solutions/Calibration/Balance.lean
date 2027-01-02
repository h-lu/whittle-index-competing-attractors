module
public import Solutions.Calibration.Memory

/-! Detector balance absorbs the two action means. A controller
without any edge to a detector contributes no covariance derivative. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Function
open scoped Classical
namespace Competing.Memory.Calibration
open Node Mass Birth
variable {m p : ℕ} {i : Ctrl m} {k l : Age p} {A : Hardware m p} {P : Plan m p}
namespace Screen
variable (F : Screen m) {r j : ℕ} {a b : Bool} {q : ℚ}
variable {S : Table m p} {ε : ℚ} {θ : Ctrl m → Tilt p}

def balanced (S : Table m p) (i : Ctrl m) (r : ℕ) :=
  ∀ a, (∑ k : Age p, F.bit a (r+(k.val+1)) * S.line i k) = 0

def invisible (S : Table m p) (i : Ctrl m) (r : ℕ) :=
  ∀ a (k : Age p), F.bit a (r+(k.val+1)) ≠ 0 → S.line i k = 0

def drift (S : Table m p) (ε : ℚ) (i : Ctrl m) (a : Bool) (r j : ℕ) :=
  ∑ k : Age p, F.coef (1-64*ε) a r j k * (S.line i k / (1-64*ε)^(k.val+1))

theorem mean_at (h : (S.make ε θ).Admissible) (hi : ref i = true) (a r j) :
    F.meanAt (S.make ε θ).device i a r j = F.drift S ε i a r j := by
  rw [meanAt,F.tail_mean]
  simp only [mean h hi]
  rfl

theorem at_zero (h : (S.make ε θ).Admissible) (hi : ref i = true)
    (hb : F.balanced S i r) (a) : F.meanAt (S.make ε θ).device i a r 0 = 0 := by
  rw [F.mean_at h hi,drift]
  have ht : 0 < 1-64*ε := h.survive
  apply (mul_eq_zero.mp (show (1-64*ε)*_ = 0 from ?_)).resolve_left ht.ne'
  rw [mul_sum,← hb a]
  refine sum_congr rfl fun k _ => ?_
  rw [coef,ite_eq_left (Nat.zero_le _),Nat.sub_zero,pow_succ]
  field_simp

theorem drift_zero (hv : F.invisible S i r) (a j) : F.drift S ε i a r j = 0 := by
  refine sum_eq_zero fun k _ => ?_
  rcases eq_or_ne (F.bit a (r+(k.val+1))) 0 with ht|ht
  · simp [coef,ht]
  rw [hv a k ht,zero_div,mul_zero]

theorem ignored (h : (S.make ε θ).Admissible) (hi : ref i = true)
    (hv : F.invisible S i r) (a b j) :
    F.moment (S.make ε θ).device i a b r j = 0 := by
  rw [moment,F.tail_second]
  refine sum_eq_zero fun k _ => sum_eq_zero fun l _ => ?_
  by_cases hk : F.bit a (r+(k.val+1)) = 0
  · simp [coef,hk]
  by_cases hl : F.bit b (r+(l.val+1)) = 0
  · simp [coef,hl]
  have ht : (S.make ε θ).move i k = 0 := by simp [Plan.move,Table.make,hv a k hk]
  have hu : (S.make ε θ).move i l = 0 := by simp [Plan.move,Table.make,hv b l hl]
  rw [steady h hi ht hu,mul_zero]

theorem hidden (h : (S.make ε θ).Admissible) (hi : ref i = true)
    (hv : F.invisible S i r) (a b) :
    F.gradient (S.make ε θ).device i a b r = 0 := by
  have hg (a j) : F.meanAt (S.make ε θ).device i a r j = 0 :=
    (F.mean_at h hi a r j).trans (F.drift_zero hv ..)
  rw [gradient,F.direct_eq (hg ..) (hg ..)]
  simp only [F.memory_eq h.legal,F.part_eq,F.ignored h hi hv,hg,mul_zero,sub_zero,
    sum_const_zero,add_zero]

end Screen
end Competing.Memory.Calibration
