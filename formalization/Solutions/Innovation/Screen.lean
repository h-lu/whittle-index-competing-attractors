module
public import Solutions.Innovation.Project
public import Solutions.Calibration.Variance

/-! Identification with the calibrated conditional covariance at the exact predecessor point. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Function
open scoped Classical
namespace Competing

open Memory Memory.Node Colony
open Empirical
namespace Innovation
variable {m p N K t u : ℕ} {P : Plan m p}

variable {b : Budget} {η : ℝ}

variable {Ω : Type} {T : ℕ} {μ : Chance Ω} {h : P.Admissible} {X : Ω → ℕ → Row m p b.N}

open Calibration

theorem occupation (b : Budget) (x : Row m p b.N) (f : State (size m p) → Bool → ℝ) :
    (∑ i, f (num (x i)) (take b.K x i))/b.N =
      ∑ j, ∑ a, z b.alpha (point b x) j a * f j a := by
  simp only [Empirical.fraction,div_mul_eq_mul_div,← sum_div]
  have he := Grouped.group_sum (num ∘ x) (move b x) f
  simp only [act_move,Function.comp_apply,nsmul_eq_mul] at he
  rw [he]
  congr 1
  refine sum_congr rfl fun j _ => sum_congr rfl fun a _ => ?_
  have hh := Grouped.fiber (num ∘ x) (move b x) (j,a)
  rw [Fintype.card_subtype] at hh
  simp only [Grouped.label,act_move,Prod.mk.injEq,Function.comp_apply] at hh
  rw [hh]

def view (F : Screen m) (A : Hardware m p) (a : Bool) (t : ℕ) (j : Node m p) :=
  (F.row A.ρ a t j:ℝ)

theorem row_cov (h : P.Admissible) (F : Screen m) (a c : Bool) (t : ℕ) (j : Node m p) (u) :
    (kernel h u j).cov (view F P.device a t) (view F P.device c t) =
      F.value P.device a c t (num j) u := by
  unfold view
  simp only [Chance.cov,kernel,Screen.value,Screen.cov,Equiv.symm_apply_apply,
    ← Rat.cast_mul,Chance.cast_E,Rat.cast_sub]

theorem covariance_screen (h : P.Admissible) (F : Screen m) (a c : Bool) (t : ℕ)
    (x : Row m p b.N) :
    (next h x (take b.K x)).E (fun y =>
      scaled P b (view F P.device a t) x y * scaled P b (view F P.device c t) x y) =
    F.noise P.device a c t (point b x) b.alpha := by
  rw [covariance,Screen.noise,← occupation]
  simp only [group,row_cov]

end Innovation
end Competing
