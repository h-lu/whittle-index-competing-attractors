module
public import Solutions.Gaussian.Trial

/-! Lévy convergence for the triangular martingale sum, under a vanishing average distance to the calibrated periodic array. -/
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


open Calibration Real Filter Topology MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace
variable {G : Screen m} {L : ℕ} {e B : ℝ} {S : Mat 2}

namespace Trial
variable {R : Trial m p}

def loss (R : Trial m p) (L : ℕ) (B e : ℝ) :=
  L * ((4+Real.exp 1) * e^3 * (thirdConst (size m p) * B^3) / √R.n +
    (e^2 * B)^2 / R.n) + (e^2 * B) * R.average L

theorem loss_eq (hn : 0 < R.n) (L : ℕ) (e B : ℝ) :
    ((R.n*L:ℕ):ℝ)*remainder (size m p) B (e/√R.n) +
      ((e/√R.n)^2 * B) * ∑ i ∈ range (R.n*L), R.distance i = R.loss L B e := by
  have hp := Nat.cast_pos (α := ℝ) |>.mpr hn
  have hs := sqrt_pos.mpr hp
  have ht : (e / √R.n)^3 = (e^2 / R.n) * (e/√R.n) := by
    rw [pow_succ,div_pow,sq_sqrt hp.le]
  rw [remainder,loss,average,Nat.cast_mul,ht,div_pow,sq_sqrt hp.le]
  field_simp

theorem Valid.estimate (hv : R.Valid h G e L S) (hr : G.Repeats P.device L) (hn : 0 < R.n)
    (he : 0 < e) {d} (hb : Limit G P d B) :
    ‖charFun (R.output G P e L : Measure (V 2)) d -
      Chance.factorAt (correction R.n * form S d)‖ ≤ R.loss L B e := by
  rw [← hv.variance hr hn,← loss_eq hn]
  exact hv.law.approximate hb (fun _ hi => triangle_bound he hi) (fun i _ => hv.simplex i)

variable {A : ℕ → Trial m p}
theorem vanishing (hn : Tendsto (fun k => (A k).n) atTop atTop)
    (ha : Tendsto (fun k => (A k).average L) atTop (𝓝 0)) (B e : ℝ) :
    Tendsto (fun k => (A k).loss L B e) atTop (𝓝 0) := by
  have hc := tendsto_natCast_atTop_atTop (R := ℝ) |>.comp hn
  have hs := tendsto_sqrt_atTop.comp hc
  simpa using! (((hs.const_div_atTop ((4+Real.exp 1)*e^3*(thirdConst (size m p)*B^3))).add
    (hc.const_div_atTop ((e^2*B)^2))).const_mul (L:ℝ)).add (ha.const_mul (e^2*B))

def gaussian (S : Mat 2) : ProbabilityMeasure (V 2) := ⟨multivariateGaussian 0 S,inferInstance⟩

theorem normal (he : 0 < e) (hl : 0 < L) (hr : G.Repeats P.device L) (hs : S.PosDef)
    (hn : Tendsto (fun k => (A k).n) atTop atTop)
    (hv : ∀ᶠ k in atTop, (A k).Valid h G e L S)
    (ha : Tendsto (fun k => (A k).average L) atTop (𝓝 0)) :
    Tendsto (fun k => (A k).output G P e L) atTop (𝓝 (gaussian S)) := by
  apply ProbabilityMeasure.tendsto_of_tendsto_charFun
  intro d
  obtain ⟨B,hb⟩ := uniform hr hl d
  let f := fun k => charFun ((A k).output G P e L : Measure (V 2)) d
  let g := fun k => Chance.factorAt (correction (A k).n * form S d)
  have hfg : Tendsto (fun k => f k - g k) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ (vanishing hn ha B e)
    filter_upwards [hv,hn.eventually (eventually_gt_atTop 0)] with k hk hkn
    exact hk.estimate hr hkn he hb
  have hc : Continuous Chance.factorAt := by unfold Chance.factorAt;fun_prop
  have hg : Tendsto g atTop (𝓝 (Chance.factorAt (form S d))) :=
    hc.continuousAt.tendsto.comp (by simpa using! ((correction_lim.comp hn).mul_const (form S d)))
  have heq : charFun (gaussian S : Measure (V 2)) d = Chance.factorAt (form S d) := by
    change charFun (multivariateGaussian 0 S) d = _
    rw [charFun_multivariateGaussian hs.posSemidef,inner_zero_right,Complex.ofReal_zero,
      zero_mul,zero_sub,Chance.factorAt,Complex.ofReal_exp,Complex.ofReal_neg,Complex.ofReal_div,
      Complex.ofReal_ofNat,form]
  rw [heq]
  simpa only [sub_add_cancel,zero_add] using hfg.add hg
end Trial

end Innovation
end Competing
