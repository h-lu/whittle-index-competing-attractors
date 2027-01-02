module
public import Solutions.Memory.Mass

/-! The positive common reset allocates 13ε to controllers, 12ε to
the extra state, 4ε to a complementary pair, and 35ε uniformly to all
word ages and the two reservoir states. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset
open scoped Classical
namespace Competing.Memory
open Node Mass
variable {m p : ℕ}

def common : Node m p → Prop
  | ctrl _ => False
  | spare => False
  | _ => True

def flip : Node m p → Node m p
  | slot a w k => slot a (fun j => !(w j)) k
  | pool u => pool (!u)
  | x => x

@[simp] theorem flip_flip (x : Node m p) : flip (flip x) = x := by cases x <;> simp [flip]

@[simp] theorem flip_common (x : Node m p) : common (flip x) ↔ common x := by
  cases x <;> simp [flip,common]

def poolSize (m p : ℕ) : ℚ := ((univ.filter (@common m p)).card:ℚ)

theorem poolSize_pos (m p : ℕ) : 0 < poolSize m p :=
  Nat.cast_pos.mpr (card_pos.mpr ⟨pool true,mem_filter.mpr ⟨mem_univ _,trivial⟩⟩)

def uniform (m p : ℕ) : Mass (Node m p) :=
  weights (fun x => if common x then 1/poolSize m p else 0)

theorem uniform_coeff (x : Node m p) :
    coeff (uniform m p) x = if common x then 1/poolSize m p else 0 := weights_coeff ..

theorem uniform_prob (m p : ℕ) : prob (uniform m p) := by
  have h := poolSize_pos m p
  refine ⟨fun f hf => sum_nonneg fun x _ => mul_nonneg (ite_nonneg (by positivity) le_rfl)
    (hf x),?_⟩
  rw [← total]
  simp_rw [uniform_coeff]
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  exact mul_one_div_cancel h.ne'

theorem uniform_symm (f : Node m p → ℚ) :
    uniform m p (f ∘ flip) = uniform m p f := by
  rw [← basis,← basis _ f]
  let e : Node m p ≃ Node m p := ⟨flip,flip,flip_flip,flip_flip⟩
  refine Fintype.sum_equiv e _ _ (fun x => ?_)
  change _ = coeff _ (flip x) * f (flip x)
  rw [uniform_coeff,uniform_coeff,flip_common];rfl

structure Hardware (m p : ℕ) where
  ε : ℚ
  width : Ctrl m → ℚ
  responsive : Ctrl m → Bool
  birth : Ctrl m → Bool → Mass (Word p)
  fair : Mass (Word p)

namespace Hardware
variable (A : Hardware m p)

def ρ := 1 - 64*A.ε

def family (i : Ctrl m) (a : Bool) := if A.responsive i then a else true

def reset : Mass (Node m p) :=
  A.ε • (push (weights A.width) ctrl + 12 • atom spare +
    (2:ℚ) • (atom first + atom mate) + (35:ℚ) • uniform m p)

theorem reset_apply (f : Node m p → ℚ) :
    A.reset f = A.ε * ((∑ i, A.width i * f (ctrl i)) + 12*f spare +
      2*(f first + f mate) + 35 * uniform m p f) := by
  simp [reset,Function.comp_def,smul_eq_mul,mul_add]

structure Legal : Prop where
  eps : 0 < A.ε
  survive : 0 < A.ρ
  widths : ∀ i, 0 < A.width i
  total : ∑ i, A.width i = 13
  one : A.width (c1 m) = 1/5
  two : A.width (c2 m) = 4/5
  neutral : A.responsive (d0 m) = false
  fixed : ∀ i, A.responsive i = false → A.birth i true = A.birth i false
  prob : ∀ i a, Mass.prob (A.birth i a)
  extra : Mass.prob A.fair

theorem reset_ctrl (i) : coeff A.reset (ctrl i) = A.ε * A.width i := by
  rw [coeff,reset_apply]
  have hz : uniform m p (flag (ctrl i)) = 0 :=
    (uniform_coeff _).trans (ite_eq_right (by simp [common]))
  simp [hz,flag,first,mate]

namespace Legal
variable {A} (h : A.Legal)
include h

theorem reset_total : A.reset (fun _ => 1) = 64*A.ε := by
  rw [reset_apply,(uniform_prob m p).2]
  simp only [mul_one,h.total];ring

theorem reset_pos (x : Node m p) : 0 < coeff A.reset x := by
  by_cases hc : common x
  · have hh : 0 < uniform m p (flag x) :=
      (one_div_pos.mpr (poolSize_pos m p)).trans_eq
        ((ite_eq_left hc).symm.trans (uniform_coeff x).symm)
    have hv (i : Node m p) : 0 ≤ flag x i := by unfold flag;split <;> norm_num
    rw [coeff,reset_apply]
    apply mul_pos h.eps
    exact add_pos_of_nonneg_of_pos (add_nonneg (add_nonneg
      (sum_nonneg fun i _ => mul_nonneg (h.widths i).le (hv _))
      (mul_nonneg (by norm_num) (hv _))) (mul_nonneg (by norm_num) (add_nonneg (hv _) (hv _))))
      (mul_pos (by norm_num) hh)
  cases x with
  | ctrl i => exact (A.reset_ctrl i).symm ▸ mul_pos h.eps (h.widths i)
  | spare =>
    rw [coeff,reset_apply]
    have hz : uniform m p (flag spare) = 0 :=
      (uniform_coeff _).trans (ite_eq_right (by simp [common]))
    simp [hz,flag,first,mate,h.eps]
  | _ => exact (hc trivial).elim

end Legal
end Hardware
end Competing.Memory
