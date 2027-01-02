module
public import Solutions.Recovery.Large

/-! Finite-time endpoint events and estimates for functions with
different bounds on and off a designated region. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset
open scoped Classical
namespace Competing
namespace FinChain
variable {X : Type*} [Fintype X] {Q : FinChain X} {x y : X} {S R : X → Prop} {n m : ℕ}
  {a e c M : ℝ} {f : X → ℝ}

def miss (S : X → Prop) (x : X) : ℝ := if S x then 0 else 1

def inside (Q : FinChain X) (n : ℕ) (x : X) (S : X → Prop) (e : ℝ) :=
  (Q.T^n) (miss S) x ≤ e

omit [Fintype X] in
theorem miss_unit (S : X → Prop) : 0 ≤ miss S ∧ miss S ≤ fun _ => 1 := by
  constructor <;> intro x <;> unfold miss <;> split <;> first | exact le_rfl | exact zero_le_one

theorem pow_const (Q : FinChain X) (n : ℕ) (c : ℝ) :
    (Q.T^n) (fun _ => c) = fun _ => c := Q.pow_fixed (Q.const c) n

theorem pow_unit (Q : FinChain X) (n : ℕ) (S : X → Prop) :
    0 ≤ (Q.T^n) (miss S) ∧ (Q.T^n) (miss S) ≤ fun _ => 1 :=
  ⟨(map_zero _).symm.le.trans (Q.pow_mono (miss_unit S).1 n),
    (Q.pow_mono (miss_unit S).2 n).trans_eq (Q.pow_const n 1)⟩

namespace inside
variable (h : Q.inside n x S e)
include h

theorem mono (hs : ∀ i, S i → R i) (he : e ≤ a) : Q.inside n x R a := by
  have ht : miss R ≤ miss S := by
    intro i
    by_cases hi : S i
    · simp [miss,hi,hs i hi]
    simpa only [miss,hi,↓reduceIte] using (miss_unit R).2 i
  exact (Q.pow_mono ht n x).trans (h.trans he)

theorem upper (hm : 0 ≤ M) (hs : ∀ i, S i → f i ≤ c)
    (hg : ∀ i, f i ≤ c + M) : (Q.T^n) f x ≤ c + M*e := by
  have he : f ≤ (fun _ => c) + M • miss S := by
    intro i
    by_cases hi : S i
    · simpa [miss,hi] using hs i hi
    simpa [miss,hi] using hg i
  have ht := Q.pow_mono he n x
  rw [map_add,map_smul,pow_const,Pi.add_apply,Pi.smul_apply,smul_eq_mul] at ht
  exact ht.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left h hm))

theorem lower (hm : 0 ≤ M) (hs : ∀ i, S i → c ≤ f i)
    (hg : ∀ i, c - M ≤ f i) : c - M*e ≤ (Q.T^n) f x := by
  have hh := h.upper (f := -f) (c := -c) hm (fun i hi => neg_le_neg (hs i hi))
    (fun i => by rw [Pi.neg_apply]; linarith [hg i])
  rw [map_neg,Pi.neg_apply] at hh
  linarith

theorem then_inside (ha : 0 ≤ a) (h' : ∀ i, S i → Q.inside m i R a) :
    Q.inside (n+m) x R (a+e) := by
  unfold inside
  rw [pow_add,mul_apply_eq_comp]
  simpa using h.upper zero_le_one h' (fun i =>
    ((Q.pow_unit m R).2 i).trans (le_add_of_nonneg_left ha))

end inside

theorem T_le_const (Q : FinChain X) (hf : ∀ i, f i ≤ c) (x : X) : Q.T f x ≤ c :=
  (Q.mono (g := fun _ => c) hf x).trans_eq (congrFun (Q.const c) x)

theorem const_le_T (Q : FinChain X) (hf : ∀ i, c ≤ f i) (x : X) : c ≤ Q.T f x :=
  (congrFun (Q.const c) x).symm.trans_le (Q.mono (f := fun _ => c) hf x)

theorem inside_zero (Q : FinChain X) (hx : S x) (he : 0 ≤ e) : Q.inside 0 x S e := by
  simpa [inside,miss,hx]

theorem inside.drop [DecidableEq X] (h : Q.inside n x S e) (hy : S y)
    (hm : 0 ≤ M) (hs : ∀ i, S i → f i ≤ c) (hg : ∀ i, f i ≤ c + M) :
    (Q.T^n) f x + (Q.mat^n) x y * (c - f y) ≤ c + M*e := by
  let g := fun i => f i + if i = y then c - f y else 0
  have hv : ∀ i, S i → g i ≤ c := by
    intro i hi
    by_cases he : i = y
    · simp [g,he]
    simpa [g,he] using hs i hi
  have ht := h.upper hm hv (fun i => by
    by_cases he : i = y
    · exact (hv i (he ▸ hy)).trans (le_add_of_nonneg_right hm)
    simpa [g,he] using hg i)
  rw [powers_apply] at ht ⊢
  simpa only [g,mul_add,sum_add_distrib,mul_ite,mul_zero,sum_ite_eq',
    mem_univ,ite_true] using ht

end FinChain
end Competing
