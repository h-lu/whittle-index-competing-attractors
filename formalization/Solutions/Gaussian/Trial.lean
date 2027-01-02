module
public import Solutions.Gaussian.Triangle
public import Competing.Profile

/-! An array allows varying sample spaces, populations and implemented quotas. The screen and hardware are held fixed. -/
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

structure Trial (m p : ℕ) where
  b : Budget
  Ω : Type
  μ : Chance Ω
  X : Ω → ℕ → Row m p b.N
  n : ℕ
  Y : ℕ → V (size m p)

namespace Trial
variable (R : Trial m p)

def score (G : Screen m) (P : Plan m p) (e : ℝ) (L : ℕ) :=
  statistic G P R.b (triangle e R.n L) (R.n*L) ∘ R.X
def output (G : Screen m) (P : Plan m p) (e : ℝ) (L : ℕ) :=
  R.μ.distribution (R.score G P e L)
def distance (t) := discrepancy R.μ R.b R.X R.Y t
def average (L : ℕ) := (∑ i ∈ range (R.n*L), R.distance i) / R.n
def matrix (G : Screen m) (P : Plan m p) (e : ℝ) (L : ℕ) : Mat 2 :=
  Matrix.of fun i j => e^2 / 3 * ∑ r ∈ range L,
    G.noise P.device (side i) (side j) (r+1) (R.Y r) R.b.alpha

structure Valid (h : P.Admissible) (G : Screen m) (e : ℝ) (L : ℕ) (S : Mat 2) : Prop where
  law : Law h R.b R.μ (R.n*L) R.X
  simplex : ∀ t, Competing.simplex (R.Y t)
  cycles : ∀ j r, r < L → R.Y (j*L+r) = R.Y r
  calibrated : R.matrix G P e L = S

def form (S : Mat 2) (d : V 2) := d.ofLp ⬝ᵥ S.mulVec d.ofLp

theorem period_sum (G : Screen m) (P : Plan m p) (e : ℝ) (L : ℕ) (d : V 2) :
    form (R.matrix G P e L) d = e^2/3 *
      ∑ i ∈ range L, moment G P d R.b.alpha i (R.Y i) := by
  let f := fun i a c => G.noise P.device a c (i+1) (R.Y i) R.b.alpha
  change _ = e^2/3 * ∑ i ∈ range L, quad d.ofLp (f i)
  rw [← quad_sum,← quad_mul]
  simp only [form,matrix,dotProduct,Matrix.mulVec,Matrix.of_apply,mul_sum,quad,LinearMap.coe_mk,
    AddHom.coe_mk,f,mul_assoc]

variable {R}
theorem Valid.variance (hv : R.Valid h G e L S) (hr : G.Repeats P.device L) (hn : 0 < R.n)
    (d : V 2) :
    (∑ i ∈ range (R.n*L), predicted G P (triangle e R.n L) d R.b.alpha R.Y i) =
      correction R.n * form S d := by
  have he (j r) (hl : r < L) :
      moment G P d R.b.alpha (j*L+r) (R.Y (j*L+r)) = moment G P d R.b.alpha r (R.Y r) := by
    have hs : j*L+r+1 ≡ r+1 [MOD L] := by simp [Nat.ModEq,add_assoc]
    rw [hv.cycles _ _ hl]
    unfold moment
    congr 1;funext a c
    simp only [Screen.noise,Screen.value,Screen.cov,hr a hs,hr c hs]
  unfold predicted
  rw [aggregate (f := fun i => moment G P d R.b.alpha i (R.Y i)) he _ hn,
    ← hv.calibrated,R.period_sum]
  ring
end Trial

end Innovation
end Competing
