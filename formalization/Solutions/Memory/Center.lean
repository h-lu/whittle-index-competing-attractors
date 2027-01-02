module
public import Solutions.Memory.Reference

/-! Symmetric contributions cancel before and after each reset.
Only the C controllers' current mass and their future excess bit
means enter the centering of the prefix H+D. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset
open scoped Classical
namespace Competing.Memory
open Node Mass
variable {m p : ℕ} {f : Node m p → ℚ}

def centered (x : Node m p) := readTest x - 1/2
def skew (f : Node m p → ℚ) := ∀ x, common x → f (flip x) = -f x

theorem coin_zero (m p) : coin m p centered = 0 := by
  rw [coin_apply];norm_num [centered,readTest,above]

theorem skew.uniform_zero (h : skew f) : uniform m p f = 0 := by
  have hv (x : Node m p) :
      coeff (uniform m p) x * (f ∘ flip) x = -(coeff (uniform m p) x * f x) := by
    by_cases hx : common x
    · rw [Function.comp_apply,h x hx,mul_neg]
    simp [uniform_coeff,hx]
  have he := uniform_symm f
  rw [← basis,← basis _ f] at he
  simp only [hv,sum_neg_distrib] at he
  rw [← basis]
  linarith

theorem ref_iff {i : Ctrl m} : ref i = false ↔ i = c1 m ∨ i = c2 m := by
  simp [ref,d0,c1,c2,Fin.le_def,Fin.ext_iff]
  omega

namespace Hardware
variable (A : Hardware m p)

theorem rolled_skew (n) : skew (A.roll n centered) := by
  intro x hx
  cases x with
  | pool u =>
    cases n with
    | zero => cases u <;> norm_num [roll,flip,centered,readTest,above]
    | succ n => rw [flip,roll_succ,roll_succ,go,go,roll_pool,coin_zero,neg_zero]
  | slot a w k =>
    rw [flip,roll_position,roll_position,coin_zero]
    split
    next hh => cases hu : w ⟨k.val+n,hh⟩ <;> norm_num [centered,readTest,above,hu]
    norm_num
  | _ => exact (False.elim hx)

theorem reset_skew (hf : skew f) :
    A.reset f = A.ε * ((∑ i, A.width i * f (ctrl i)) + 12*f spare) := by
  have he : f mate = - f first := hf first trivial
  rw [reset_apply,he,hf.uniform_zero];ring

structure Balanced (b : Age p → ℚ) : Prop where
  fair : ∀ k, A.fair (readBit k) = 1/2
  means : ∀ i k, A.birth i (ref i) (readBit k) = 1/2 + if ref i then 0 else b k

namespace Legal
variable {A} (h : A.Legal) {b : Age p → ℚ}
include h

theorem low_width : ∑ i, (if ref i then 0 else A.width i) = 1 := by
  have hu (i) : (if ref i then 0 else A.width i) =
      (if c1 m = i then A.width (c1 m) else 0) + (if c2 m = i then A.width (c2 m) else 0) := by
    have he : c1 m ≠ c2 m := by simp [c1,c2]
    by_cases h1 : c1 m = i
    · subst i;simp [ref_iff.mpr (Or.inl rfl : c1 m = c1 m ∨ c1 m = c2 m),he.symm]
    by_cases h2 : c2 m = i
    · subst i;simp [ref_iff.mpr (Or.inr rfl : c2 m = c1 m ∨ c2 m = c2 m),he]
    have hi : ref i = true := Bool.eq_true_of_not_eq_false (fun h' =>
      (ref_iff.mp h').elim (Ne.symm h1) (Ne.symm h2))
    simp [hi,h1,h2]
  simp [hu,sum_add_distrib,h.one,h.two]
  norm_num

theorem reset_centered : A.reset centered = -A.ε/2 := by
  have hf : skew (centered : Node m p → ℚ) := A.rolled_skew 0
  have hu (i) : A.width i * centered (ctrl i : Node m p) =
      A.width i / 2 - if ref i then 0 else A.width i := by
    unfold centered readTest
    rw [above]
    cases ref i <;> simp <;> ring
  rw [A.reset_skew hf]
  simp only [hu,sum_sub_distrib,← sum_div,h.total,h.low_width]
  have hs : centered (spare : Node m p) = -1/2 := by norm_num [centered,readTest,above]
  rw [hs];ring

theorem reset_roll (hb : A.Balanced b) (k : Age p) :
    A.reset (A.roll (k.val+1) centered) = A.ε * b k := by
  have hs (a : Bool) : (fun w => centered (slot a w k : Node m p)) =
      readBit k - fun _ => 1/2 := rfl
  have hx : A.roll (k.val+1) centered spare = 0 := by
    rw [roll_spare,hs,map_sub,prob_const h.extra,hb.fair,sub_self]
  have hu (i) : A.width i * A.roll (k.val+1) centered (ctrl i) =
      (if ref i then 0 else A.width i) * b k := by
    rw [roll_controller,word,push_apply,Function.comp_def,hs,map_sub,prob_const (h.prob ..),
      hb.means]
    split <;> ring
  rw [A.reset_skew (A.rolled_skew _),hx,mul_zero,add_zero]
  simp only [hu,← sum_mul,h.low_width,one_mul]

end Legal
end Hardware
end Competing.Memory
