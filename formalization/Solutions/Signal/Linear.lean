module
public import Solutions.Innovation.Screen

/-! Evaluation of a rational test on real signed mass. Iterate the actual reference kernel and remove its constant reset contribution on the zero-sum space. -/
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

open Mass

def pair (v : V (size m p)) (f : Node m p → ℚ) :=
  Innovation.project (fun i => (f i:ℝ)) v

theorem eval (v : V (size m p)) (f : Node m p → ℚ) :
    pair v f = ∑ i, v (num i) * f i := by
  unfold pair
  simp only [Innovation.project,LinearMap.coe_mk,AddHom.coe_mk,← num.sum_comp
    (fun j => v j * (f (num.symm j):ℝ)),Equiv.symm_apply_apply]

theorem flag_eq (i : Node m p) : pair v (flag i) = v (num i) := by
  rw [eval]
  simp [flag,apply_ite Rat.cast,mul_ite]

theorem plus (v : V (size m p)) (f g : Node m p → ℚ) :
    pair v (fun x => f x + g x) = pair v f + pair v g := by
  simp only [eval,Rat.cast_add,mul_add,sum_add_distrib]

theorem times (v : V (size m p)) (c : ℚ) (f : Node m p → ℚ) :
    pair v (fun x => c * f x) = (c:ℝ) * pair v f := by
  simp only [eval,Rat.cast_mul,mul_sum,mul_left_comm (c:ℝ)]

theorem sum {I : Type} (s : Finset I) (v : V (size m p)) (f : I → Node m p → ℚ) :
    pair v (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, pair v (f i) := by
  simp only [eval,Rat.cast_sum,mul_sum]
  rw [sum_comm]

theorem constant (v : V (size m p)) (c : ℚ) :
    pair v (fun _ => c) = mass v * (c:ℝ) := by
  simp only [pair,Innovation.project,LinearMap.coe_mk,AddHom.coe_mk,mass,sum_mul]

theorem scan_pair (v : V (size m p)) : pair v readTest = scan m p v := by
  rw [scan_eq,through]
  simp only [pair,Innovation.project,LinearMap.coe_mk,AddHom.coe_mk,readTest,above_iff,
    Equiv.apply_symm_apply]
  simp [apply_ite Rat.cast,mul_ite,← sum_filter]
  congr 1;ext;simp

theorem step (h : A.Legal) (v : V (size m p)) (f : Node m p → ℚ) :
    pair (h.Q.forward v) f = pair v (A.evolve normal f) := by
  simp only [pair,Innovation.project,LinearMap.coe_mk,AddHom.coe_mk,FinChain.forward_apply,
    sum_mul,h.Q_entry]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  simp only [mul_assoc,← Rat.cast_mul,← mul_sum,← Rat.cast_sum,A.row_sum]

theorem raised (h : A.Legal) (v : V (size m p)) (k : ℕ) (f : Node m p → ℚ) :
    pair ((h.Q.forward^k) v) f = pair v (A.iterate k f) := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ',mul_apply_eq_comp,step,ih]
    rw [Hardware.iterate,Hardware.iterate,iterate_succ_apply]

def late (A : Hardware m p) (k : Age p) (x : Node m p) :=
  A.ρ^(k.val+1)*A.roll (k.val+1) Memory.centered x

theorem scan_late (h : A.Legal) (hv : mass v = 0) (k : Age p) :
    scan m p ((h.Q.forward^(k.val+1)) v) = pair v (late A k) := by
  rw [← scan_pair,raised,h.expand]
  have he (x) : ((A.ρ^(k.val+1)) • A.roll (k.val+1) readTest +
        (fun _ => A.trace readTest (k.val+1)) : Node m p → ℚ) x =
      late A k x + (A.trace readTest (k.val+1) + A.ρ^(k.val+1)/2) := by
    have hl : A.roll (k.val+1) readTest x =
        A.roll (k.val+1) Memory.centered x + 1/2 := by
      generalize k.val+1 = l
      induction l generalizing x with
      | zero => simp [Hardware.roll,Memory.centered]
      | succ l ih =>
        rw [A.roll_succ,A.roll_succ,funext ih]
        change A.go (normal x) x (A.roll l Memory.centered + fun _ => 1/2) = _
        rw [map_add,prob_const (h.go_prob ..)]
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,hl,late];ring
  rw [funext he,plus,constant,hv,zero_mul,add_zero]

end Signal
end Competing
