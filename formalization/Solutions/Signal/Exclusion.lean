module
public import Solutions.Signal.Direct
public import Solutions.Detector.Channel
public import Solutions.Opening.Rest

/-! Averaging over the receiving copies exactly restores the full sending average. The disturbances may vary between copies. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Function
open scoped Classical
namespace Competing

open Memory Memory.Node Colony
open Empirical Calibration
namespace Signal
variable {m p n : ℕ} {P : Plan m p} {A : Hardware m p}
variable {v : V (size m p)} {b : Budget} {t : ℕ}

open Calendar
variable {G : Type} [Fintype G] {C : Circuit G} {g : G}

theorem restored (hg : g ≠ C.fire) (y : Fin C.n → ℝ) :
    (∑ i ∈ C.pool g, (C.feed y g i - C.avg y g)) = 0 := by
  have hp : 0 < (C.number g:ℝ) := by exact_mod_cast C.positive _
  have hh : (101:ℝ) ≤ C.number g := by exact_mod_cast Circuit.Valid.more hg
  have he (i) (hi : i ∈ C.pool g) :
      ((C.number g:ℝ)-1) * (C.feed y g i - C.avg y g) = C.avg y g - y i := by
    have hk := C.mem_pool.mp hi
    have hz := Circuit.Valid.exclusion y (hk.trans_ne hg)
    dsimp only at hz
    rw [hk] at hz
    linarith only [hz]
  apply mul_left_cancel₀ (by linarith : (C.number g:ℝ)-1 ≠ 0)
  rw [mul_zero,mul_sum,sum_congr rfl he,sum_sub_distrib,sum_const,nsmul_eq_mul,
    C.pool_size,Circuit.avg,mul_div_cancel₀ _ hp.ne',sub_self]

theorem average (hg : g ≠ C.fire) (y d : Fin C.n → ℝ) {x : Fin C.n → ℝ} {z r : ℝ}
    (he : ∀ i, C.group i = g → x i = z + r*(C.feed y g i-C.avg y g) + d i) :
    C.avg x g = z + C.avg d g := by
  have hp : 0 < (C.number g:ℝ) := by exact_mod_cast C.positive _
  rw [Circuit.avg,sum_congr rfl (fun i hi => he _ (C.mem_pool.mp hi)),
    sum_add_distrib,sum_add_distrib,← mul_sum,restored hg,mul_zero,add_zero,
    sum_const,nsmul_eq_mul,C.pool_size,add_div,mul_div_cancel_left₀ _ hp.ne']
  rfl

theorem channel_avg {I : Type} [Fintype I] (U : Logic.Table I)
    (x : Fin U.circuit.n → ℝ) (a b : Bool) :
    (∑ j, (U.channel a b j:ℝ)*x j) =
      U.circuit.avg x (.first a b) := by
  simp only [Logic.Table.channel,apply_ite Rat.cast,ite_mul,Rat.cast_zero,zero_mul,← sum_filter,
    ← mul_sum,Rat.cast_div,Rat.cast_one,Circuit.avg,U.count_first,Circuit.pool]
  push_cast;ring

theorem signed_avg {I : Type} [Fintype I] (U : Logic.Table I)
    (x : Fin U.circuit.n → ℝ) (a : Bool) :
    (∑ j, (U.coeff a j:ℝ)*x j) =
      Logic.delta (U.circuit.avg x) (.first a) := by
  simp only [Logic.Table.coeff,Rat.cast_sub,sub_mul,sum_sub_distrib,channel_avg,Logic.delta]

end Signal
end Competing
