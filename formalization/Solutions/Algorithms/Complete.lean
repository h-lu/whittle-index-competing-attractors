module
public import Solutions.Algorithms.Certificate
public import Solutions.Optimizer.Rational

/-! Termination of the finite Bellman search. Recover the real maximizing
bias after solving rational Poisson equations, using uniqueness up to a constant. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset
open scoped Classical
namespace Competing

namespace FinChain
variable {I : Type*} [Fintype I] [DecidableEq I] {Q : FinChain I}

theorem positive_one (h : ∀ i j, 0 < Q.P i j) : Q.Positive :=
  ⟨1,one_pos,by rw [pow_one]; exact h⟩

theorem RationalRows.recover (h : Q.RationalRows) (hp : Q.Positive) (r : I → ℚ)
    {x : I} {c : ℝ} {v : I → ℝ} (hv : ∀ i, c + v i = (r i : ℝ) + Q.T v i) :
    ∃ (a : ℚ) (g : I → ℚ), c = a ∧ ∀ i, v i - v x = (g i : ℝ) := by
  have : Nonempty I := ⟨x⟩
  obtain ⟨a,g,h0,hg⟩ := h.poisson hp r x
  obtain ⟨p,hw⟩ := Q.stationary
  have he := (hw.gain hv).symm.trans (hw.gain (h := fun i => (g i : ℝ)) hg)
  let w := v - fun _ => v x
  have ht (i) : (a : ℝ) + w i = (r i : ℝ) + Q.T w i := by
    unfold w
    rw [map_sub,Q.const,Pi.sub_apply,Pi.sub_apply,← he]
    linarith [hv i]
  have eq := hp.bias_unique (x := x) (g := fun i => (g i : ℝ))
    (show w x = 0 from sub_self _) (by simp [h0]) ht hg
  exact ⟨a,g,he,fun i => congrFun eq i⟩

end FinChain

namespace Alg.Problem
variable {I J : Type} [Fintype I] {D : Problem I J}

structure Valid (D : Problem I J) : Prop where
  inhabited : Nonempty I
  legal : ∀ i, ∃ a, D.allowed i a
  pos : ∀ i a j, 0 < (D.row i a j : ℝ)
  total : ∀ i a, ∑ j, (D.row i a j : ℝ) = 1

theorem cast_offer (D : Problem I J) (i : I) (a : J) (h : I → ℚ) :
    (D.offer h i a : ℝ) =
      (D.reward i a : ℝ) + ∑ j, (D.row i a j : ℝ) * (h j : ℝ) := by
  simp only [offer,Rat.cast_add,Rat.cast_sum,Rat.cast_mul]

theorem Cert.selector {v : ℚ} {h : I → ℚ} (hv : D.Cert v h) :
    ∃ f : I → J, (∀ i, D.allowed i (f i)) ∧
      (∀ i, (v:ℝ) + h i = (D.reward i (f i) : ℝ) +
        ∑ j, (D.row i (f i) j : ℝ) * h j) ∧
      ∀ i a, D.allowed i a → (D.reward i a : ℝ) +
        (∑ j, (D.row i a j : ℝ) * h j) ≤ (v:ℝ) + h i := by
  choose f hf he using fun i => (hv i).1
  refine ⟨f,hf,fun i => ?_,fun i a ha => ?_⟩
  · rw [← cast_offer,← Rat.cast_add,he]
  · rw [← cast_offer,← Rat.cast_add]
    exact_mod_cast (hv i).2 a ha

theorem Valid.complete [Fintype J] (hD : D.Valid) : ∃ v h, D.Cert v h := by
  let x := Classical.choice hD.inhabited
  choose allowed ha using hD.legal
  have : Nonempty J := ⟨allowed x⟩
  let select := fun i a => if D.allowed i a then a else allowed i
  let R : FinControl I J :=
    { kernel := fun a =>
        { P := fun i j => D.row i (select i a) j
          nonneg := fun i j => (hD.pos ..).le
          total := fun i => hD.total .. }
      reward := fun i a => D.reward i (select i a) }
  obtain ⟨f,g,h,hg,he,hu⟩ := R.adjusted
  let F := fun i => select i (f i)
  have hf (i) : D.allowed i (F i) := by
    unfold F select
    split
    · assumption
    · exact ha _
  have hp : (R.chain f).Positive := FinChain.positive_one fun i j => hD.pos i (F i) j
  have hr : (R.chain f).RationalRows := fun i j => ⟨D.row i (F i) j,rfl⟩
  have hg' (i) : g i = g x := congrFun (hp.constant hg x) i
  have he' (i) : g x + h i = (D.reward i (F i) : ℝ) + (R.chain f).T h i :=
    (congrArg (· + h i) (hg' i).symm).trans (he i)
  obtain ⟨v,w,hv,hw⟩ := hr.recover hp (fun i => D.reward i (F i)) (x := x) he'
  have hval (i a) (h : D.allowed i a) : select i a = a := ite_eq_left h
  have hadj (i a) : (D.offer w i a : ℝ) =
      (D.reward i a : ℝ) + (∑ j, (D.row i a j : ℝ) * h j) - h x := by
    rw [cast_offer]
    simp only [← hw,mul_sub,sum_sub_distrib,← sum_mul,hD.total,one_mul]
    ring
  refine ⟨v,w,fun i => ⟨⟨F i,hf i,?_⟩,fun a ha' => ?_⟩⟩
  · apply Rat.cast_injective (α := ℝ)
    rw [Rat.cast_add,← hv,← hw,hadj,← add_sub_assoc,he']
    rfl
  · rw [← Rat.cast_le (K := ℝ),Rat.cast_add,← hv,← hw,hadj,← add_sub_assoc]
    apply sub_le_sub_right
    have h' := (hu i a).2
    rw [hg' i] at h'
    change (D.reward i (select i a) : ℝ) +
      (∑ j, (D.row i (select i a) j : ℝ) * h j) ≤ _ at h'
    rwa [hval i a ha'] at h'

end Alg.Problem
end Competing
