module
public import Solutions.Memory.Response

/-! Every nonzero response is on a word of the appropriate family.
This proves the sign ordering of each of the two memory blocks. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset
open scoped Classical
namespace Competing.Memory
open Node Mass Pricing
variable {m p : ℕ}

def topBlock (m p : ℕ) := univ.filter fun j : State (size m p) => top (num.symm j) = true

theorem top_mem (x : Node m p) : num x ∈ topBlock m p ↔ top x = true := by simp [topBlock]

theorem top_prefix (m p : ℕ) : Prefix (topBlock m p) := by
  intro i hi j hj
  obtain ⟨x,rfl⟩ := num.surjective i
  obtain ⟨y,rfl⟩ := num.surjective j
  rw [top_mem,top_iff] at hi ⊢
  exact (weak_order key hj.le).trans_lt hi

theorem slot_precedes {u v : Word p} {i j : Age p} (h : u i = v j) :
    num (slot true u i : Node m p) < num (slot false v j) := by
  apply order
  simp only [key,h,↓reduceIte,Bool.false_eq_true]
  split_ifs <;> omega

theorem slot_side (a : Bool) (u : Word p) (i : Age p) (j : Ctrl m) :
    (u i = true ∧ num (slot a u i : Node m p) < num (ctrl j)) ∨
    (u i = false ∧ num (ctrl j) < num (slot a u i : Node m p)) := by
  rcases slot_rank (m := m) a u i with ⟨h,h'⟩|⟨h,h'⟩
  · exact Or.inl ⟨h,order key (by rw [show key (ctrl j : Node m p) = 3+j.val from rfl];omega)⟩
  exact Or.inr ⟨h,order key (by rw [show key (ctrl j : Node m p) = 3+j.val from rfl];omega)⟩

namespace Hardware
variable {A : Hardware m p} {x y : Node m p} {i : Ctrl m} {a : Bool}

def spread (A : Hardware m p) (i : Ctrl m) (a : Bool) (y : Node m p) :=
  ∑ k : Age p, A.ρ^(k.val+1) * coeff (A.word i a k) y

theorem coeff_eq (A : Hardware m p) (i y) :
    coeff (A.response (ctrl i)) y = A.spread i true y - A.spread i false y := by
  simp only [coeff,response_apply,effect_apply,mul_sub,sum_sub_distrib,spread]

theorem born (hi : A.responsive i = true) (hu : 0 < A.spread i a y) :
    ∃ w k, y = slot a w k := by
  by_contra! he
  have hz (k : Age p) : coeff (A.word i a k) y = 0 := by
    rw [word,coeff,push_apply]
    have hx : flag y ∘ (fun w => slot (A.family i a) w k) = 0 := by
      ext w
      simp [flag,family,hi,he w k]
    rw [hx,map_zero]
  simp [spread,hz] at hu

namespace Legal
variable (h : A.Legal)
include h

theorem spread_nonneg (i a y) : 0 ≤ A.spread i a y :=
  sum_nonneg fun _ _ => mul_nonneg (pow_nonneg h.survive.le _)
    (plus_coeff (h.word_prob ..).1 y)

theorem support (hh : coeff (A.response x) y ≠ 0) :
    ∃ i, x = ctrl i ∧ ∃ a w k, y = slot a w k ∧
      (coeff (A.response x) y > 0 ↔ a = true) := by
  cases x with
  | ctrl i =>
    have hi : A.responsive i = true := Bool.eq_true_of_not_eq_false (fun he => hh
      (by rw [h.inactive he];rfl))
    refine ⟨i,rfl,?_⟩
    rcases lt_or_gt_of_ne hh with hl|hu
    · have hv := hl
      rw [coeff_eq] at hv
      obtain ⟨w,k,he⟩ := born hi ((h.spread_nonneg i true y).trans_lt (sub_neg.mp hv))
      exact ⟨false,w,k,he,iff_of_false hl.not_gt (by simp)⟩
    have hv := hu
    rw [coeff_eq] at hv
    obtain ⟨w,k,he⟩ := born hi ((h.spread_nonneg i false y).trans_lt (sub_pos.mp hv))
    exact ⟨true,w,k,he,iff_of_true hu rfl⟩
  | _ => exact (hh rfl).elim

theorem block_order (x : Node m p) (u : Bool) :
    ordered (fun j => coeff (A.response x) (num.symm j))
      (univ.filter fun j => top (num.symm j) = u) := by
  intro j hj k hk ht hv
  obtain ⟨y,rfl⟩ := num.surjective j
  obtain ⟨z,rfl⟩ := num.surjective k
  simp only [Equiv.symm_apply_apply,mem_filter,mem_univ,true_and] at hj hk ht hv
  obtain ⟨_,_,a,w,i,rfl,he⟩ := h.support ht.ne
  obtain ⟨_,_,b,v,l,rfl,hf⟩ := h.support hv.ne'
  have ha : a = false := Bool.eq_false_iff.mpr (mt he.mpr ht.not_gt)
  rw [ha,hf.mp hv]
  exact slot_precedes (hk.trans hj.symm)

theorem cuts (x : Node m p) (hs : 0 < 1 + A.response x (fun y => if top y then 1 else 0))
    (s) (h₁ : Prefix s) : 0 < 1 + ∑ j ∈ s, coeff (A.response x) (num.symm j) := by
  apply check_prefix h₁ (top_prefix m p)
  · rw [reindex,h.zero]
  · rw [partial_sum]
    simpa only [top_mem] using hs
  · exact h.block_order x true
  have he : (topBlock m p)ᶜ = univ.filter (fun j => top (num.symm j) = false) := by
    ext; simp [topBlock]
  rw [he];exact h.block_order x false

end Legal
end Hardware
end Competing.Memory
