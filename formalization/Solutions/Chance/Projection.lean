module
public import Solutions.Chance.Holder

/-! The product-law projection inequality. A replacement of a block may be
arbitrary. This gives a finite-size power bound with no entropy error term. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Function
open scoped Classical
namespace Competing
namespace Chance
variable {X Y Z I J : Type}

variable [DecidableEq I] (μ : I → Chance X) (s : Finset I) (x : I → X)
    [Fintype J] [DecidableEq J] (a : I → J) (p : (I → X) → Prop) (q : J → (I → X) → Prop)

theorem project (hk : 1 < Fintype.card J)
    (hp : ∀ j y, p y → q j y)
    (hq : ∀ i y z, q (a i) (update y i z) = q (a i) y) :
    ((over μ s x).pr p) ^ (Fintype.card J - 1) ≤ ∏ j, (over μ s x).pr (q j) := by
  have hn : 0 < Fintype.card J - 1 := by omega
  induction s using Finset.induction_on generalizing p q with
  | empty =>
    rw [empty]
    by_cases hh : p x
    · change ind (p x) ^ _ ≤ ∏ j, ind (q j x)
      simp [hh,fun j => hp j x hh]
    change ind (p x) ^ _ ≤ _
    rw [no hh,zero_pow hn.ne']
    exact prod_nonneg fun _ _ => pos ..
  | @insert i s hi ih =>
    let ν := over μ s x
    let f (z : X) := ν.pr (fun y => p (update y i z))
    let g (j : J) (z : X) := ν.pr (fun y => q j (update y i z))
    have h₀ (z) : 0 ≤ f z := pos ..
    have h₁ (j z) : f z ≤ g j z := ν.incl (fun _ => hp _ _)
    have h₂ (z) : f z ^ (Fintype.card J - 1) ≤ ∏ j, g j z := by
      refine ih _ _ (fun _ _ => hp _ _) (fun l y u => ?_)
      by_cases h : l = i
      · subst l;rw [update_idem]
      rw [update_comm h,hq]
    let t := univ.erase (a i)
    have ht : t.card = Fintype.card J - 1 := card_erase_of_mem (mem_univ _)
    have hz (z) : g (a i) z = ν.pr (q (a i)) := by simp only [g,hq]
    have h₃ (z) : f z ^ t.card ≤ (∏ j ∈ t, g j z) * ν.pr (q (a i)) := by
      rw [ht,← hz z]
      exact (h₂ z).trans_eq (prod_erase_mul _ _ (mem_univ _)).symm
    simp only [insert μ s x hi,put,pr_bind,pr_map]
    change (μ i).E f ^ _ ≤ ∏ j, (μ i).E (g j)
    rw [← prod_erase_mul _ _ (mem_univ (a i))]
    have he := (μ i).geometric (ht.symm ▸ hn : 0 < t.card) h₀
      (fun j _ => h₁ j) (ν.pos _) h₃
    rw [ht] at he
    rw [show g (a i) = fun _ => ν.pr (q (a i)) from funext hz,const]
    exact he

theorem block (hk : 1 < Fintype.card J) {r : (I → X) → Prop}
    (h : ∀ j y z, p y → (∀ i, a i ≠ j → y i = z i) → r z) :
    ((over μ s x).pr p) ^ (Fintype.card J - 1) ≤ ((over μ s x).pr r) ^ (Fintype.card J) := by
  let q (j : J) (z : I → X) := ∃ y, p y ∧ ∀ i, a i ≠ j → y i = z i
  have he (i : I) y z : q (a i) (update y i z) = q (a i) y := by
    refine propext (exists_congr fun u => and_congr_right fun _ => forall_congr' fun l => ?_)
    exact forall_congr' fun hl => by rw [update_of_ne (show l ≠ i from fun h' => hl (congrArg _ h'))]
  refine (project μ s x a p q hk (fun _ y hy => ⟨y,hy,fun _ _ => rfl⟩) he).trans ?_
  rw [← card_univ,← prod_const]
  exact prod_le_prod₀ (fun _ _ => pos ..) fun j _ => incl _ fun z ⟨y,hy,he⟩ => h j y z hy he

end Chance
end Competing
