module
public import Solutions.Gaussian.Bounds
public import Solutions.Gaussian.Distribution

/-! Finite characteristic-function error in terms of the mean distance from the nominal states. The estimate keeps the initial transient. -/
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
open scoped RealInnerProductSpace
variable {G : Screen m} {w : ℕ → ℝ} {d : V 2}

variable {B R : ℝ} {Y : ℕ → V (size m p)}
open MeasureTheory

def discrepancy (μ : Chance Ω) (b : Budget) (X : Ω → ℕ → Row m p b.N)
    (Y : ℕ → V (size m p)) (t : ℕ) :=
  μ.E fun z => ‖point b (X z t) - Y t‖

def predicted (G : Screen m) (P : Plan m p) (w : ℕ → ℝ) (d : V 2) (q : ℝ)
    (Y : ℕ → V (size m p)) (t : ℕ) := w t ^ 2 * moment G P d q t (Y t)

def remainder (k : ℕ) (B R : ℝ) :=
  (4+Real.exp 1) * (R^3 * (thirdConst k * B^3)) + (R^2 * B)^2

theorem one_error (h : P.Admissible) (hb : Limit G P d B) (hw : |w t| ≤ R)
    (hy : Competing.simplex (Y t)) :
    Chance.term μ X (chain h b) (weighted G P b w d) (predicted G P w d b.alpha Y) t ≤
      remainder (size m p) B R + (R^2 * B) * discrepancy μ b X Y t := by
  have hr := (abs_nonneg _).trans hw
  have hp := hb.pos
  have hk := third_pos (size_pos m p)
  have hs : w t ^ 2 ≤ R^2 := sq_le_sq.mpr (hw.trans (le_abs_self R))
  have hv : |predicted G P w d b.alpha Y t| ≤ R^2 * B := by
    rw [predicted,abs_mul,abs_of_nonneg (sq_nonneg _)]
    exact mul_le_mul hs (hb.bound _ _ hy) (abs_nonneg _) (sq_nonneg _)
  rw [discrepancy,← μ.mul,← μ.const (remainder _ _ _),← μ.add]
  refine μ.mono fun z => ?_
  let x := X z t
  have h₁ : (chain h b t x).E (fun y => |weighted G P b w d t x y|^3) ≤
      R^3 * (thirdConst (size m p) * B^3) := by
    simp only [weighted,abs_mul,mul_pow,Chance.mul]
    exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hw 3) (third h x (hb.scalar _))
      (Chance.lower _ fun _ => by positivity) (by positivity)
  have h₂ : |(chain h b t x).E (fun y => weighted G P b w d t x y ^ 2) -
        predicted G P w d b.alpha Y t| ≤ R^2 * B * ‖point b x - Y t‖ := by
    rw [moment_weighted,predicted,← mul_sub,abs_mul,abs_of_nonneg (sq_nonneg _),mul_assoc]
    exact mul_le_mul hs (hb.compare ..) (abs_nonneg _) (sq_nonneg _)
  have h₃ := sq_le_sq.mpr (hv.trans (le_abs_self _))
  unfold remainder
  rw [add_right_comm _ ((R^2*B)^2)]
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left h₁ (by positivity)) h₂) h₃

theorem Law.approximate (hx : Law h b μ T X) (hb : Limit G P d B)
    (hw : ∀ i, i < T → |w i| ≤ R) (hy : ∀ i, i < T → Competing.simplex (Y i)) :
    ‖charFun (μ.distribution (statistic G P b w T ∘ X) : Measure (V 2)) d -
       Chance.factorAt (∑ i ∈ range T, predicted G P w d b.alpha Y i)‖ ≤
      T * remainder (size m p) B R + (R^2 * B) * ∑ i ∈ range T, discrepancy μ b X Y i := by
  rw [Chance.char]
  simp only [comp_apply,inner_statistic]
  have ha (i) (hi : i < T) : 0 ≤ predicted G P w d b.alpha Y i :=
    mul_nonneg (sq_nonneg _) (G.quad_nonneg h.legal (hy i hi) _ _ _)
  refine (hx.follows.approximate (fun _ _ x => mean_weighted h x) ha).trans ?_
  refine (sum_le_sum (s := range T) fun i hi =>
    one_error h hb (hw i (mem_range.mp hi)) (hy i (mem_range.mp hi))).trans_eq ?_
  rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,← mul_sum]

end Innovation
end Competing
