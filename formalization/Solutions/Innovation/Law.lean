module
public import Solutions.Empirical.Delay
public import Solutions.Reuse.ConditionalConcentration
public import Solutions.Chance.Chernoff
public import Solutions.Delay.Swap

/-! A labelled one-step law and its exact, centred innovation. The test may depend on the entire state history. -/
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

def centre (P : Plan m p) (b : Budget) (x : Row m p b.N) :=
  (P.device.arm 0).real.fluid b.alpha (point b x)

def diff (P : Plan m p) (b : Budget) (x y : Row m p b.N) := point b y - centre P b x

def error (P : Plan m p) (b : Budget) (x : ℕ → Row m p b.N) : ℕ → V (size m p)
  | 0 => 0
  | i+1 => diff P b (x i) (x (i+1))

def Law (h : P.Admissible) (b : Budget) (μ : Chance Ω) (T : ℕ)
    (X : Ω → ℕ → Row m p b.N) : Prop :=
  ∀ i, i < T → ∀ G : Ω → Row m p b.N → ℝ,
    (∀ z w, (∀ j, j ≤ i → X z j = X w j) → G z = G w) →
    μ.E (fun z => G z (X z (i+1))) =
    μ.E (fun z => (next h (X z i) (take b.K (X z i))).E (G z))

theorem initial (h : P.Admissible) (x : Row m p b.N) :
    Law h b (reel h b.N T) T (actual P b x) := by
  intro i hi G hg
  apply tomorrow h (active b.K) x _ hi
  intro y z w he
  exact congrFun (hg z w (fun j hj => Colony.seen P (active b.K) x j
    fun k hk => he k (hk.trans_le hj))) y

open Concentration Real
theorem step_bound (h : P.Admissible) (x : Row m p b.N) :
    (next h x (take b.K x)).E (fun y =>
      exp (rate (size m p) * b.N * ‖diff P b x y‖^2)) ≤ bound (size m p) := by
  have hd := h.legal.stochastic 0
  rw [Chance.expand]
  refine le_trans (le_of_eq ?_) (Concentration.step_bound hd (num ∘ x) (move b x))
  refine Fintype.sum_equiv (index m p b.N) _ _ fun y => ?_
  rw [pop h 0,center,step_center hd _ _ (quotas b x)]
  rfl

theorem Law.test (hx : Law h b μ T X) (hi : t < T)
    (G : Row m p b.N → Row m p b.N → ℝ) :
    μ.E (fun z => G (X z t) (X z (t+1))) =
      μ.E (fun z => (next h (X z t) (take b.K (X z t))).E (G (X z t))) :=
  hx t hi (fun z => G (X z t)) (fun _ _ he => congrArg G (he t le_rfl))

theorem Law.exp_bound (hx : Law h b μ T X) (hi : t < T) :
    μ.E (fun z => exp (rate (size m p) * b.N * ‖error P b (X z) (t+1)‖^2)) ≤
      bound (size m p) := by
  rw [show (fun z => exp (rate (size m p) * b.N * ‖error P b (X z) (t+1)‖^2)) =
        (fun z => exp (rate (size m p) * b.N * ‖diff P b (X z t) (X z (t+1))‖^2)) from rfl,
    hx.test hi (fun x y => exp (rate (size m p) * b.N * ‖diff P b x y‖^2))]
  exact μ.upper fun z => step_bound h (X z t)

def tail (d N : ℕ) (a : ℝ) := bound d / exp (rate d * N * a^2)

theorem Law.single (hx : Law h b μ T X) (hi : t < T) (ha : 0 ≤ η) :
    μ.pr (fun z => η < ‖error P b (X z) (t+1)‖) ≤ tail (size m p) b.N η := by
  refine le_trans (μ.markov (exp_pos _) (fun _ => (exp_pos _).le) ?_)
    (div_le_div_of_nonneg_right (hx.exp_bound hi) (exp_pos _).le)
  exact fun z hz => exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (sq_le_sq' ((neg_nonpos.mpr (norm_nonneg _)).trans ha) hz.le)
    (mul_nonneg (rate_pos (h.legal.stochastic 0).1).le b.N_real.le))

def Small (P : Plan m p) (b : Budget) (T : ℕ) (η : ℝ) (x : ℕ → Row m p b.N) :=
  ∀ i, i ≤ T → ‖error P b x i‖ ≤ η

theorem Law.small (hx : Law h b μ T X) (ha : 0 ≤ η) :
    μ.pr (fun z => ¬Small P b T η (X z)) ≤ T * tail (size m p) b.N η := by
  refine le_trans ?_ (le_of_eq (congrArg (fun n : ℕ => (n:ℝ) * tail (size m p) b.N η) (card_range T)))
  refine μ.all_le (range T) (fun i z => η < ‖error P b (X z) (i+1)‖) ?_
    (fun i hi => hx.single (mem_range.mp hi) ha)
  intro z hz
  unfold Small at hz
  push Not at hz
  obtain ⟨_|i,hi,hf⟩ := hz
  · simp [error] at hf;linarith
  exact ⟨i,mem_range.mpr (by omega),hf⟩

end Innovation
end Competing
