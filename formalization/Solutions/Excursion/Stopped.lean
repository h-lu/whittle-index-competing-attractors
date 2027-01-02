module
public import Solutions.Excursion.Fixed

/-! Stopping on the fixed ball removes any bias drift on visits to it.
The price for tracking a fixed block is the probability of an earlier visit. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter Topology Finset Real
open scoped Classical
namespace Competing.FinChain
variable {X : Type*} [Fintype X] {Q : FinChain X} {S B : X → Prop} {x : X} {n : ℕ}
  {e a : ℝ}

def stopped (Q : FinChain X) (B : X → Prop) : FinChain X where
  P i j := if B i then if i = j then 1 else 0 else Q.P i j
  nonneg i j := by split_ifs <;> first | exact Q.nonneg i j | exact le_rfl | exact zero_le_one
  total i := by by_cases hi : B i <;> simp [hi,Q.total]

theorem stopped_T (Q : FinChain X) (B : X → Prop) (g : X → ℝ) (x : X) :
    (Q.stopped B).T g x = if B x then g x else Q.T g x := by
  by_cases hx : B x <;> simp [apply,stopped,hx,ite_mul]

theorem stopped_miss (Q : FinChain X) (B S : X → Prop) (n : ℕ) :
    ((Q.stopped B).T^n) (miss S) ≤
      (Q.T^n) (miss S) + ∑ j ∈ range n, (Q.T^j) (miss fun y => ¬B y) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',pow_succ',mul_apply_eq_comp,mul_apply_eq_comp,sum_range_succ']
    conv_rhs =>
      enter [2,1,2,j]
      rw [pow_succ',mul_apply_eq_comp]
    rw [← map_sum,← add_assoc,← map_add,pow_zero]
    intro x
    rw [Pi.add_apply,stopped_T]
    split
    next hx =>
      have hl : (0 : X → ℝ) ≤ ((Q.stopped B).T^n) (miss S) := ((Q.stopped B).pow_unit n S).1
      have he := (Q.mono (hl.trans ih) x)
      rw [map_zero,Pi.zero_apply] at he
      exact (((Q.stopped B).pow_unit n S).2 x).trans (by simp [miss,hx];simpa [miss] using he)
    next hx =>
      exact (Q.mono ih x).trans (le_add_of_nonneg_right (by simp [miss,hx]))

theorem inside.stopped (h : Q.inside n x S e)
    (hh : ∀ j < n, Q.inside j x (fun y => ¬B y) a) :
    (Q.stopped B).inside n x S (e+n*a) := by
  refine (Q.stopped_miss B S n x).trans ?_
  rw [Pi.add_apply,Finset.sum_apply]
  exact add_le_add h ((sum_le_sum (g := fun _ => a) fun j hj => hh j (mem_range.mp hj)).trans_eq
    (by simp))

theorem absorbing.stopped_drift (h : Q.absorbing B) (x : X) :
    Q.duration B x - (Q.stopped B).T (Q.duration B) x = miss B x := by
  rw [stopped_T,miss]
  split
  · exact sub_self _
  next hx => linarith [(h.eq x).trans (ite_eq_right hx)]

end Competing.FinChain
