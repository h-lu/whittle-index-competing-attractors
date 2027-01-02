module
public import Solutions.Gaussian.Third
public import Solutions.Innovation.Screen
public import Solutions.Calibration.Strict

/-! Projections of the two-dimensional sum use the same innovation date and the conditional variance at its predecessor. -/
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

def scalar (G : Screen m) (P : Plan m p) (d : V 2) (t : ℕ) (j : Node m p) :=
  blend d.ofLp fun a => view G P.device a (t+1) j

def moment (G : Screen m) (P : Plan m p) (d : V 2) (q : ℝ) (t : ℕ) (x : V (size m p)) :=
  quad d.ofLp fun a c => G.noise P.device a c (t+1) x q

def oneStep (G : Screen m) (P : Plan m p) (b : Budget) (t : ℕ) (x y : Row m p b.N) :=
  vec (fun j : Fin 2 => scaled P b (view G P.device (side j) (t+1)) x y)

def statistic (G : Screen m) (P : Plan m p) (b : Budget) (w : ℕ → ℝ)
    (T : ℕ) (x : ℕ → Row m p b.N) :=
  ∑ i ∈ range T, w i • oneStep G P b i (x i) (x (i+1))

def weighted (G : Screen m) (P : Plan m p) (b : Budget) (w : ℕ → ℝ) (d : V 2)
    (t : ℕ) (x y : Row m p b.N) := w t * scaled P b (scalar G P d t) x y

theorem scalar_eq (x y : Row m p b.N) :
    scaled P b (scalar G P d t) x y =
      blend d.ofLp (fun a => scaled P b (view G P.device a (t+1)) x y) := by
  simp only [scalar,scaled,project,blend,LinearMap.coe_mk,AddHom.coe_mk,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  ring

theorem inner_step (x y : Row m p b.N) :
    ⟪oneStep G P b t x y,d⟫ = scaled P b (scalar G P d t) x y := by
  rw [scalar_eq]
  simp only [PiLp.inner_apply,oneStep,vec_apply,Real.inner_apply,blend,
    LinearMap.coe_mk,AddHom.coe_mk]
  exact sum_congr rfl fun _ _ => mul_comm ..

theorem inner_statistic (z : Ω) :
    ⟪statistic G P b w T (X z),d⟫ = Chance.partialSum X (weighted G P b w d) T z := by
  simp only [statistic,sum_inner,real_inner_smul_left,inner_step,Chance.partialSum,weighted]

theorem mean_weighted (h : P.Admissible) (x : Row m p b.N) :
    (chain h b t x).E (weighted G P b w d t x) = 0 := by
  unfold chain weighted
  rw [Chance.mul,centered,mul_zero]

theorem scalar_moment (h : P.Admissible) (x : Row m p b.N) :
    (chain h b t x).E (fun y => (scaled P b (scalar G P d t) x y)^2) =
      moment G P d b.alpha t (point b x) := by
  simp only [chain,scalar_eq,← quad_sq,moment,quad,LinearMap.coe_mk,AddHom.coe_mk,Chance.sum,
    Chance.right,Chance.mul,covariance_screen]

theorem moment_weighted (h : P.Admissible) (x : Row m p b.N) :
    (chain h b t x).E (fun y => (weighted G P b w d t x y)^2) =
      (w t)^2 * moment G P d b.alpha t (point b x) := by
  simp only [weighted,mul_pow,Chance.mul,scalar_moment]

end Innovation
end Competing
