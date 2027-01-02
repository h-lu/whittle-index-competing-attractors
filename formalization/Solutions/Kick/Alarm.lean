module
public import Solutions.Kick.Primary

/-! The alarm and output use nonnegative ordinary signal weights
after budget compensation. Only the alarm weight is needed here. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset
namespace Competing.Calendar.Circuit
variable {X : Type} [Fintype X] {C : Circuit X} {a : X}

structure Alarm (C : Circuit X) (a : X) : Prop where
  valid : C.Valid
  separate : a ≠ C.inp
  distinct : a ≠ C.fire
  weight : ∀ x, x = a ∨ x = C.fire → C.cost x + 2 ≤ C.intended a x
  positive : ∀ x, x = a ∨ x = C.fire → ∀ j, 0 ≤ C.intended j x

theorem average_unit {C : Circuit X} {x : Fin C.n → ℝ} (hx : ∀ j, x j ∈ Set.Icc (0:ℝ) 1)
    (a) : C.avg x a ∈ Set.Icc (0:ℝ) 1 := by
  refine ⟨div_nonneg (sum_nonneg fun i _ => (hx i).1) (by positivity),?_⟩
  rw [avg,div_le_iff₀ (by exact_mod_cast C.positive a : 0 < (C.number a:ℝ)),one_mul]
  simpa [pool_size] using (sum_le_sum (s := C.pool a) fun i _ => (hx i).2)

theorem feed_pos {x : Fin C.n → ℝ} (hx : ∀ j, 0 ≤ x j) (a i) : 0 ≤ C.feed x a i :=
  div_nonneg (sum_nonneg fun j _ => hx j) (by positivity)

theorem feed_full {x : Fin C.n → ℝ} (ha : a ≠ C.fire)
    (hx : ∀ j, C.group j = a → x j = 1) (i) : C.feed x a i = 1 := by
  have hp : 0 < (C.senders a i).card := by
    have := Valid.more ha
    have := C.minimum a i
    omega
  have hh (j) (hj : j ∈ C.senders a i) := hx j (C.eligible.mp hj).2
  rw [feed,sum_congr rfl hh,sum_const,nsmul_eq_mul,mul_one,div_self (by positivity)]

theorem Valid.send_pos (h : C.Valid) {x : Fin C.n → ℝ} (hx : ∀ j, 0 ≤ x j) (i) :
    0 ≤ C.send x i true := by
  rw [signal]
  exact sum_nonneg fun j _ => mul_nonneg (Rat.cast_nonneg.mpr (h.cross ..)) (feed_pos hx _ _)

theorem Alarm.net (h : C.Alarm a) {x y : Fin C.n → ℝ} (hx : ∀ j, 0 ≤ x j)
    (hy : ∀ j, 0 ≤ y j) (ha : ∀ j, C.group j = a → x j = 1)
    {i} (hi : C.group i = a ∨ C.group i = C.fire) : 2 ≤ C.net x y i := by
  have hs := single_le_sum (s := univ)
    (f := fun g => (C.intended g (C.group i):ℝ) * C.feed x g i)
    (fun g _ => mul_nonneg (Rat.cast_nonneg.mpr (h.positive _ hi g)) (feed_pos hx g i))
    (mem_univ a)
  rw [feed_full h.distinct ha,mul_one] at hs
  have hw := (Rat.cast_le (K := ℝ)).mpr (h.weight _ hi)
  push_cast at hw
  rw [Circuit.net]
  linarith [h.valid.send_pos hy i]

end Competing.Calendar.Circuit
