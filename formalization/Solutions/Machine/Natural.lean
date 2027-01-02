module
public import Solutions.Machine.Run

/-! Arithmetic with unary counters. Multiplication, powers and
division have explicit size checks on the operands or results. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Function
namespace Competing.Calendar.Machine

variable {I J : Type} {p : Scale I} {a b : I → ℕ}
variable {X Y Z W : Type} [Reg X] [Reg Y] [Reg Z] [Reg W]
variable {x : I → X} {y : I → Y} {z : I → Z}


namespace Fast

theorem eq_const (ha : Fast p x a) (c : ℕ) :
    Fast p x (fun i => a i == c) := ha.map (Simple.id.same c)

theorem le (ha : Fast p x a) (hb : Fast p x b) (hs : Small p b) :
    Fast p x (fun i => decide (a i ≤ b i)) := by
  refine (ha.sub hb hs).zero.congr (fun i => ?_)
  simp [Nat.sub_eq_zero_iff_le]

theorem lt (ha : Fast p x a) (hb : Fast p x b) (hs : Small p b) :
    Fast p x (fun i => decide (a i < b i)) := ha.inc.le hb hs

theorem eq (ha : Fast p x a) (hb : Fast p x b) (hu : Small p a) (hs : Small p b) :
    Fast p x (fun i => decide (a i = b i)) := by
  refine ((ha.le hb hs).both (hb.le ha hu)).congr fun i => ?_
  exact Bool.eq_iff_iff.mpr (by simp [le_antisymm_iff])

theorem double (ha : Fast p x a) (hs : Small p a) : Fast p x (fun i => 2*a i) := by
  exact (ha.add ha hs).congr (fun _ => (two_mul _).symm)

theorem toNat {v : I → Bool} (hv : Fast p x v) : Fast p x (fun i => (v i).toNat) :=
  (hv.branch (nat 1) (nat 0)).congr fun i => by cases v i <;> rfl

theorem pow (ha : Fast p x a) (hb : Fast p x b) (hu : Small p a) (hs : Small p b)
    (hg : Small p (fun i => a i^b i)) :
    Fast p x (fun i => a i^b i) := by
  have hh : Small (p.during b) (fun u => a u.arg ^ u.k) := by
    refine (hg.inc.outer).mono fun u => ?_
    rcases Nat.eq_zero_or_pos (a u.arg) with hz|hz
    · rw [hz];cases u.k <;> simp
    exact (Nat.pow_le_pow_right hz u.bound.le).trans (Nat.le_succ _)
  refine repeatSteps (fun i k => a i ^ k) hb hs ((nat 1).congr (fun _ => (pow_zero _).symm)) ?_
  simp only [pow_succ]
  exact previous.mul ha.outer hh hu.outer

theorem div (ha : Fast p x a) (hb : Fast p x b) (hu : Small p a) (hs : Small p b)
    (hp : ∀ i, 0 < b i) : Fast p x (fun i => a i / b i) := by
  let r := fun i k => min k (a i / b i)
  refine (repeatSteps r ha hu ((nat 0).congr (fun _ => (Nat.zero_min _).symm)) ?_).congr
    (fun i => min_eq_right (Nat.div_le_self ..))
  have hh : Fast (p.during a) (entry x r)
      (fun u => decide ((u.k+1) * b u.arg ≤ a u.arg)) :=
    (index.inc.mul hb.outer hu.index.inc hs.outer).le ha.outer hu.outer
  refine (hh.branch index.inc previous).congr fun u => ?_
  simp only [r,decide_eq_true_eq,← Nat.le_div_iff_mul_le (hp _)]
  split <;> omega

end Fast
end Competing.Calendar.Machine
