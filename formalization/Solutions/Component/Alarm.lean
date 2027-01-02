module
public import Solutions.Component.Equations

/-! Part of the control table. These rational coefficient tests
are applied before any equality of the alarm copies is known. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Competing.Memory Function
namespace Competing.Calendar
variable {n t s r j : ℕ} {P : Layout n} {w δ ε : ℚ} {θ : Trim n} {v : Values n} {q : ℝ}

namespace Circuit
variable {X : Type} [Fintype X] {C : Circuit X} {a : X} {i : Fin C.n}

structure Response (C : Circuit X) (a : X) : Prop extends C.Alarm a where
  self : C.intended a a = 16
  bias : C.cost a = 8
  threshold : C.cost C.fire = 6
  direct : C.intended a C.fire = 8
  alone : ∀ b, b ≠ a → C.intended b C.fire = 0
  localFire : ∀ b, C.coef b C.fire true = 0
  external : C.ext C.fire = false

theorem full_avg {x : Fin C.n → ℝ} (hx : ∀ j, C.group j = a → x j = 1) :
    C.avg x a = 1 :=
  sub_eq_zero.mp (abs_nonpos_iff.mp (avg_bound fun j hj => by rw [hx j hj,sub_self,abs_zero]))

theorem Valid.feedback {x : Fin C.n → ℝ} (hj : C.group i ≠ C.fire)
    (hi : x i ≤ 1) (h : 6/10 ≤ C.avg x (C.group i)) :
    596/1000 ≤ C.feed x (C.group i) i := by
  have hm : (101:ℝ) ≤ C.number (C.group i) := by exact_mod_cast Valid.more hj
  have he := Valid.exclusion x hj
  dsimp only at he
  apply le_of_mul_le_mul_left _ (show 0 < (C.number (C.group i):ℝ)-1 by linarith)
  linarith [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (C.number (C.group i)))]

namespace Response
variable (h : C.Response a) {x y : Fin C.n → ℝ}
include h

theorem rearm (hx : ∀ j, x j ∈ Set.Icc (0:ℝ) 1)
    (hy : ∀ j, 0 ≤ y j) (hi : C.group i = a) (hp : 6/10 ≤ C.avg x a) :
    153/100 ≤ C.net x y i := by
  have hv := Valid.feedback (hi.trans_ne h.distinct) (hx i).2 (hi.symm ▸ hp)
  rw [hi] at hv
  have hs := single_le_sum (s := univ)
    (f := fun g => (C.intended g a:ℝ) * C.feed x g i)
    (fun g _ => mul_nonneg (Rat.cast_nonneg.mpr (h.positive _ (Or.inl rfl) g))
      (feed_pos (fun j => (hx j).1) g i)) (mem_univ a)
  rw [h.self,Rat.cast_ofNat] at hs
  rw [Circuit.net,hi,h.bias,Rat.cast_ofNat]
  linarith [h.valid.send_pos hy i]

theorem output (x y : Fin C.n → ℝ) :
    C.net x y C.output = 8*C.avg x a - 6 := by
  have hz : C.send y C.output true = 0 := by
    rw [C.signal,weighted]
    simp [C.output_group,h.localFire]
  rw [Circuit.net,hz,add_zero,C.output_group,h.threshold,sum_eq_single a,h.direct,
    C.feed_ne _ (C.output_group.trans_ne h.distinct.symm)]
  · norm_num
  · intro b _ hb;rw [h.alone b hb,Rat.cast_zero,zero_mul]
  simp

end Response
end Circuit
end Competing.Calendar
