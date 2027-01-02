module
public import Solutions.Background.Couple

/-! Every Whittle and isolated decision has an absolute label pivot for
each controller. Pivots at unoccupied controllers may be arbitrary. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Function
open scoped Classical
namespace Competing

open Memory Memory.Node Colony
namespace Background
variable {m p N K t u : ℕ} {P : Plan m p}

def Sorted (x : Row m p N) (a : Fin N → Bool) :=
  ∀ j, ∃ c : Fin (N+1), ∀ i, x i = ctrl j → a i = decide (i.val < c.val)

theorem ordered (x : Row m p N) (K) : Sorted x (take K x) := by
  intro j
  let S := univ.filter fun i => x i = ctrl j ∧ take K x i = true
  by_cases h : S.Nonempty
  · let l := S.max' h
    have ⟨hl,ht⟩ := (mem_filter.mp (S.max'_mem h)).2
    change x l = ctrl j at hl
    change take K x l = true at ht
    refine ⟨l.succ,fun i hi => ?_⟩
    rw [Bool.eq_iff_iff,decide_eq_true_eq,Fin.val_succ,Nat.lt_succ_iff]
    constructor
    · exact fun ha => S.le_max' i (mem_filter.mpr ⟨mem_univ _,hi,ha⟩)
    intro hv
    rcases (show i ≤ l from hv).eq_or_lt with rfl|hu
    · exact ht
    have he : label x i < label x l :=
      Prod.Lex.lt_iff.mpr (Or.inr ⟨congrArg num (hi.trans hl.symm),hu⟩)
    exact decide_eq_true ((Colony.earlier (mem_univ _) he).trans (of_decide_eq_true ht))
  refine ⟨0,fun i hi => ?_⟩
  simp only [Fin.val_zero,Nat.not_lt_zero,decide_false]
  exact Bool.eq_false_iff.mpr (fun ht => h ⟨i,mem_filter.mpr ⟨mem_univ _,hi,ht⟩⟩)

theorem constant (x : Row m p N) (b : Bool) : Sorted x (fun _ => b) := by
  intro j
  cases b
  · exact ⟨0,by simp⟩
  exact ⟨Fin.last _,fun i _ => (decide_eq_true i.isLt).symm⟩

theorem policy_sorted (x : Row m p N) (K a t : ℕ) (R : ℕ → Prop) (b : Bool) :
    Sorted x (policy R a b K t x) := by
  intro j
  by_cases hu : R t ∧ lane (ctrl j : Node m p)
  · by_cases hv : t < a
    · obtain ⟨c,hc⟩ := constant x b j
      exact ⟨c,fun i hi => by rw [policy,ite_eq_left (by rw [hi];exact hu),ite_eq_left hv];exact hc i hi⟩
    obtain ⟨c,hc⟩ := ordered x K j
    exact ⟨c,fun i hi => by rw [policy,ite_eq_left (by rw [hi];exact hu),ite_eq_right hv];exact hc i hi⟩
  obtain ⟨c,hc⟩ := constant x (ref j) j
  exact ⟨c,fun i hi => by rw [policy,ite_eq_right (by rw [hi];exact hu),hi,normal];exact hc i hi⟩

def Regular (π : Colony.Rule m p N) := ∀ t x, Sorted x (π t x)
theorem active_regular (K) : Regular (active (m := m) (p := p) (N := N) K) :=
  fun _ x => ordered x K
theorem isolated_regular (R a b K) : Regular (policy (m := m) (p := p) (N := N) R a b K) :=
  fun t x => policy_sorted x K a t R b

theorem listing {π : Colony.Rule m p N} (h : Regular π) (x : Path m p N) (s : ℕ) :
    ∃ w : ListOf m p N, ∀ t, t < p+2 → ∀ i j, x (s+t) i = ctrl j →
       π (s+t) (x (s+t)) i = rule w i t (ctrl j) := by
  choose w hw using fun t : Fin (p+2) => h (s+t.val) (x (s+t.val))
  exact ⟨w,fun t ht i j hj => by rw [rule,dite_eq_left ht];exact hw ⟨t,ht⟩ j i hj⟩

end Background
end Competing
