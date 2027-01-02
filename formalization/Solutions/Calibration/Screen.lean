module
public import Solutions.Calibration.Moments

/-! A pair of rational projections. On a memory state the projection
is the future discounted sum of centred bits, plus a common constant
removed from every column. The date r here is an action date. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Function
open scoped Classical
namespace Competing.Memory.Calibration
open Node Mass Birth
variable {m p : ℕ} {i : Ctrl m} {k l : Age p} {A : Hardware m p} {P : Plan m p}

structure Screen (m : ℕ) where
  bit : Bool → ℕ → ℚ
  control : Bool → ℕ → Ctrl m → ℚ

namespace Screen
variable (F : Screen m) {r j : ℕ} {a b : Bool} {q : ℚ}

def weight (q : ℚ) (a : Bool) (t j : ℕ) (k : Age p) :=
  if j ≤ k.val then q^(k.val-j)*F.bit a (t+(k.val-j)) else 0

def row (q : ℚ) (a : Bool) (t : ℕ) : Node m p → ℚ
  | ctrl i => F.control a t i
  | slot _ w j => ∑ k, F.weight q a t j.val k * halfBit k w
  | pool u => F.bit a t * ((if u then 1 else 0) - 1/2)
  | spare => F.bit a t * (-1/2)

def coef (q : ℚ) (a : Bool) (r j : ℕ) (k : Age p) :=
  if j ≤ k.val then q^(k.val-j)*F.bit a (r+(k.val+1)) else 0

def tail (q : ℚ) (a : Bool) (r j : ℕ) (w : Word p) :=
  ∑ k, F.coef q a r j k * halfBit k w

theorem at_word (q a r) (j : Age p) (u w) :
    F.row q a (r+(j.val+1)) (slot u w j) = F.tail q a r j.val w := by
  rw [row,tail]
  refine sum_congr rfl fun k _ => ?_
  rw [weight,coef];split
  · rw [show r+(j.val+1)+(k.val-j.val) = r+(k.val+1) by omega]
  rfl

theorem tail_last (q a r) (w : Word p) : F.tail q a r (p+1) w = 0 := by
  apply sum_eq_zero
  intro k _
  rw [coef,ite_eq_right (by omega),zero_mul]

theorem tail_mean (u : Mass (Word p)) (q a r j) :
    u (F.tail q a r j) = ∑ k, F.coef q a r j k * u (halfBit k) := by
  unfold tail
  rw [eval_sum u _ (fun k w => F.coef q a r j k * halfBit k w)]
  simp only [eval_mul]

theorem tail_second (u : Mass (Word p)) (q a b r j) :
    u (fun w => F.tail q a r j w * F.tail q b r j w) =
    ∑ k, ∑ l, F.coef q a r j k * F.coef q b r j l * u (prodBit k l) := by
  have he (w : Word p) : F.tail q a r j w * F.tail q b r j w =
      ∑ k, ∑ l, F.coef q a r j k * F.coef q b r j l * prodBit k l w := by
    unfold tail prodBit
    rw [sum_mul]
    simp only [mul_sum]
    refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
    ring
  simp only [he]
  rw [eval_sum u _ (fun k w => ∑ l, F.coef q a r j k * F.coef q b r j l * prodBit k l w)]
  refine sum_congr rfl fun k _ => ?_
  rw [eval_sum u _ (fun l w => F.coef q a r j k * F.coef q b r j l * prodBit k l w)]
  simp only [eval_mul]

def moment (A : Hardware m p) (i : Ctrl m) (a b : Bool) (r j : ℕ) :=
  change A i (fun w => F.tail A.ρ a r j w * F.tail A.ρ b r j w)

def meanAt (A : Hardware m p) (i : Ctrl m) (a : Bool) (r j : ℕ) :=
  change A i (F.tail A.ρ a r j)

def reset (A : Hardware m p) (a t) := A.reset (F.row A.ρ a t)

def cov (A : Hardware m p) (a b : Bool) (t : ℕ) (x : Node m p) (d : Bool) :=
  let u := A.step d x
  let f := F.row A.ρ a t
  let g := F.row A.ρ b t
  u (fun y => f y * g y) - u f * u g

theorem cov_symm (A : Hardware m p) (a b t x d) : F.cov A a b t x d = F.cov A b a t x d := by
  unfold cov;dsimp only
  simp only [mul_comm]

end Screen
end Competing.Memory.Calibration
