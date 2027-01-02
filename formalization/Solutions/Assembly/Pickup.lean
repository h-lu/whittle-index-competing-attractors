module
public import Solutions.Assembly.Returns

/-! A selected reading is the minimum of the represented output
and twice the selection weight. Sum the last circuit's readings
and clip, preserving both the lower bound and the exact zero. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Function
open scoped Classical
namespace Competing.Calendar.Assembly
open Machine
variable {I : Type} {v u p a b : ℝ}
namespace Spec
open Wire Line
variable [Fintype I] {S : Spec I} {z : S.Trace} {d t : ℕ → ℝ} {k l : ℕ}
variable {x : Analog}

def sample (S : Spec I) (y : Wire S → ℝ) (i : Bool) :=
  min (y (bank (.data (S.out i)))) (2*y (bank .weight))

namespace Powered
variable (H : S.Powered z d t x)
include H

theorem start_pick (k i) : z (k+2) (Wire.shift i ⟨0,S.cycles_pos⟩) = S.sample (z k) i := by
  rw [H.eqn,row,dite_eq_left rfl,at_sub,at_pin,at_pin,H.eqn,H.eqn k (excess _),row,row,
    at_sub,at_pin,at_smul,at_pin,(H.vector ..).read]
  push_cast
  exact min_gate (H.vector ..) (mul_nonneg (by norm_num) (H.vector ..).1)

theorem delay_value (k i) (j : Fin S.cycles) :
    z (k+2+j.val) (Wire.shift i j) = S.sample (z k) i := by
  rcases j with ⟨j,hj⟩
  induction j with
  | zero => exact H.start_pick k i
  | succ j ih =>
    change z (k+2+(j+1)) _ = _
    rw [← add_assoc,H.eqn,row,dite_eq_right (by simp),at_pin,(H.vector ..).read]
    exact ih (by omega)

theorem window_value (hl : S.cycles+2 ≤ l) (i) :
    z l (emit i) = read (∑ j : Fin S.cycles, S.sample (z (l-3-j.val)) i) := by
  have hp := S.cycles_pos
  conv_lhs => rw [show l = l-1+1 by omega,H.eqn,row,at_collect]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  have he : l-1 = l-3-j.val+2+j.val := by omega
  rw [he,H.delay_value]

theorem external (hk : k < S.cycles) (h₀ : k ≠ 5) (h₁ : k ≠ 6) (j i) :
    S.sample (z (k+j*S.cycles)) i = 0 := by
  rw [sample,H.outside_all hk h₀ h₁,mul_zero,min_eq_right (H.vector ..).1]

theorem picked (hk : k = 4 ∨ k = 5) (j i) :
    S.sample (z (k+1+j*S.cycles)) i =
      min (discount j*S.contents x j (S.out i)) (2*(discount j*z k (sync .pick))) := by
  unfold sample
  rw [show z _ (bank (.data (S.out i))) = _ from congrFun (H.correct hk j) (.data (S.out i)),
      show z _ (bank .weight) = _ from congrFun (H.correct hk j) .weight]
  rfl

theorem high (hk : k = 4 ∨ k = 5) (hw : 1/2 ≤ z k (sync .pick))
    {j i} (hh : S.contents x j (S.out i) = 1) :
    S.sample (z (k+1+j*S.cycles)) i = discount j := by
  rw [H.picked hk j i,hh,mul_one,min_eq_left]
  nlinarith [(discount_unit j).1]

theorem low {i} (hh : S.contents x (k/S.cycles) (S.out i) = 0) :
    S.sample (z k) i = 0 := by
  let m := k % S.cycles
  let j := k / S.cycles
  have he : k = m+j*S.cycles := by unfold m j;rw [mul_comm,Nat.mod_add_div]
  have hm : m < S.cycles := Nat.mod_lt _ S.cycles_pos
  rw [he]
  by_cases ht : m = 5 ∨ m = 6
  · have ha : m-1 = 4 ∨ m-1 = 5 := by omega
    rw [show m+j*S.cycles = (m-1)+1+j*S.cycles by omega,H.picked ha]
    change S.contents x j (S.out i) = 0 at hh
    rw [hh,mul_zero,min_eq_left]
    exact mul_nonneg (by norm_num) (mul_nonneg (discount_unit _).1 (H.vector ..).1)
  exact H.external hm (by omega) (by omega) _ _

end Powered
end Spec
end Competing.Calendar.Assembly
