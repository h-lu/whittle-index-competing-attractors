module
public import Solutions.Chance.Events
public import Mathlib.Analysis.SpecialFunctions.Exp

/-! Exponential bounds that retain the small variance of a non-reservoir draw. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Function
open scoped Classical
namespace Competing
namespace Chance
variable {X Y Z I J : Type}

open Real
variable (μ : Chance X) {a b t : ℝ} {f : X → ℝ}

theorem markov {p : X → Prop} (ha : 0 < a) (hf : ∀ x, 0 ≤ f x)
    (hp : ∀ x, p x → a ≤ f x) : μ.pr p ≤ μ.E f / a := by
  rw [le_div_iff₀ ha,pr,← right]
  apply μ.mono
  intro x
  by_cases h : p x
  · rw [yes h,one_mul];exact hp x h
  rw [no h,zero_mul];exact hf x

theorem mgf (ht : |t| ≤ 1/2) (hf : ∀ x, |f x| ≤ 2)
    (hm : μ.E f = 0) (hb : μ.E (fun x => f x ^ 2) ≤ b) :
    μ.E (fun x => exp (t*f x)) ≤ exp (t^2*b) := by
  have h (x) : exp (t*f x) ≤ t^2 * f x ^ 2 + t*f x + 1 := by
    have hu : |t*f x| ≤ 1 := by
      rw [abs_mul]
      exact (mul_le_mul ht (hf _) (abs_nonneg _) (by norm_num)).trans (by norm_num)
    linarith [(abs_le.mp (abs_exp_sub_one_sub_id_le hu)).2]
  apply (μ.mono h).trans
  rw [add,add,mul,mul,hm,const,mul_zero,add_zero]
  exact (add_le_add_left (mul_le_mul_of_nonneg_left hb (sq_nonneg t)) _).trans (add_one_le_exp _)

variable [DecidableEq I] (ν : I → Chance X) (s : Finset I) (x : I → X) {g : I → X → ℝ}

theorem chernoff (hb : 0 < b) (ha : 0 ≤ a) (hab : a ≤ b)
    (hf : ∀ i ∈ s, ∀ z, |g i z| ≤ 2)
    (hm : ∀ i ∈ s, (ν i).E (g i) = 0)
    (hv : ∀ i ∈ s, (ν i).E (fun z => g i z ^ 2) ≤ b) :
    (over ν s x).pr (fun y => a*s.card ≤ ∑ i ∈ s, g i (y i)) ≤
      exp (-(a^2/(4*b))*s.card) := by
  let u := a/(2*b)
  have hu : 0 ≤ u := by unfold u;positivity
  have ht : |u| ≤ 1/2 := by rw [abs_of_nonneg hu];exact (div_le_iff₀ (by positivity)).mpr (by linarith)
  refine le_trans (markov _ (exp_pos (u*(a*s.card))) (f := fun y => exp (u*∑ i ∈ s, g i (y i)))
    (fun _ => exp_nonneg _) fun _ h => exp_monotone (mul_le_mul_of_nonneg_left h hu)) ?_
  simp only [mul_sum,exp_sum]
  rw [product ν x s (fun i z => exp (u*g i z)),div_le_iff₀ (exp_pos _),← exp_add,
    show -(a^2/(4*b))*s.card + u*(a*s.card) = (s.card:ℝ)*(u^2*b) by
      unfold u;field_simp;ring,exp_nat_mul]
  refine (prod_le_prod₀ (g := fun _ => exp (u^2*b))
    (fun _ _ => lower _ fun _ => exp_nonneg _)
    (fun i hi => mgf _ ht (hf i hi) (hm _ hi) (hv _ hi))).trans_eq (prod_const ..)

theorem tails (hb : 0 < b) (ha : 0 ≤ a) (hab : a ≤ b)
    (hf : ∀ i ∈ s, ∀ z, |g i z| ≤ 2)
    (hm : ∀ i ∈ s, (ν i).E (g i) = 0)
    (hv : ∀ i ∈ s, (ν i).E (fun z => g i z ^ 2) ≤ b) :
    (over ν s x).pr (fun y => a*s.card ≤ |∑ i ∈ s, g i (y i)|) ≤
      2*exp (-(a^2/(4*b))*s.card) := by
  have h := chernoff ν s x hb ha hab (g := fun i z => -g i z)
    (by simpa using hf) (by simpa only [neg,neg_eq_zero] using hm)
    (by simpa only [neg_sq] using hv)
  rw [two_mul]
  exact (cover _ fun _ hx => by simpa only [sum_neg_distrib] using le_abs.mp hx).trans
    (add_le_add (chernoff ν s x hb ha hab hf hm hv) h)

end Chance
end Competing
