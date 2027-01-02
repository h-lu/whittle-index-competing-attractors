module
public import Solutions.Innovation.Drift
public import Solutions.Chance.Price

/-! Uniform innovation-ball probabilities, and a finite sequence of prescribed scaled drifts after an observed exit. -/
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

open Real Chance
variable {c r B : ℝ} {v : ℕ → ℝ}

theorem prescribe (hc : Margin h c) (hr : |r / √b.N| ≤ c) (x : Row m p b.N)
    (hb : 0 ≤ B) (hl : 2*(size m p:ℝ) ≤ B^2) :
    1/4 * exp (-(2/c*r^2)) ≤
      (next h x (take b.K x)).pr (fun y => ‖shiftError P b r x y‖ ≤ B) := by
  refine (push hc hr x).pay ?_ (push_square hc hr x)
  have hp : 0 < B^2 := (mul_pos (by norm_num) (Nat.cast_pos.mpr (size_pos ..))).trans_le hl
  let ν := (push hc hr x).law
  have hu : ν.pr (fun y => ¬‖shiftError P b r x y‖ ≤ B) ≤ 1/2 := by
    refine (ν.markov hp (fun _ => sq_nonneg _) ?_).trans
      ((div_le_div_of_nonneg_right (spread hc hr x) hp.le).trans ?_)
    · intro y hy
      exact pow_le_pow_left₀ hb (not_le.mp hy).le 2
    rw [div_le_iff₀ hp];linarith
  rw [Chance.compl] at hu
  unfold ν at hu
  linarith

def chain (h : P.Admissible) (b : Budget) (_ : ℕ) (x : Row m p b.N) :=
  next h x (take b.K x)

def tilts (hc : Margin h c) (hv : ∀ i, |v i / √b.N| ≤ c) (i : ℕ) (x : Row m p b.N) :
    Density (chain h b i x) := push hc (hv i) x

def tilt (hx : Law h b μ T X) (hc : Margin h c) (hv : ∀ i, |v i / √b.N| ≤ c) :=
  Path.density (tilts hc hv) (show Follows μ X (chain h b) T from hx)

variable (hx : Law h b μ T X) (hc : Margin h c) (hv : ∀ i, |v i / √b.N| ≤ c)

theorem perturbed : Follows (tilt hx hc hv).law X
    (fun i x => (push hc (hv i) x).law) T :=
  Path.changed (tilts hc hv) (show Follows μ X (chain h b) T from hx)

theorem price (hb : ∀ i, i < T → |v i| ≤ B) :
    μ.E (fun z => (tilt hx hc hv).w z ^ 2) ≤ exp (T*(2/c*B^2)) := by
  refine Path.square (tilts hc hv) (show Follows μ X (chain h b) T from hx)
    (fun i hi x => (push_square hc (hv i) x).trans ?_)
  have hp := (hc true (pool true)).pos
  exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (sq_le_sq.mpr ((hb i hi).trans (le_abs_self _))) (by positivity))

theorem pay (hb : ∀ i, i < T → |v i| ≤ B) {A : Ω → Prop}
    (ha : 1/2 ≤ (tilt hx hc hv).law.pr A) :
    1/4 * exp (-(T*(2/c*B^2))) ≤ μ.pr A :=
  (tilt hx hc hv).pay ha (price hx hc hv hb)

theorem prior (ht : t ≤ T) (hz : ∀ i, i < t → v i = 0) {f : Ω → ℝ} (hf : Known X t f) :
    (tilt hx hc hv).law.E f = μ.E f := by
  refine (Path.endpoint (tilts hc hv) (show Follows μ X (chain h b) T from hx) hf ht).trans ?_
  refine μ.congr fun z => ?_
  suffices Chance.Path.weight X (tilts hc hv) t z = 1 by rw [this,one_mul]
  apply prod_eq_one
  intro i hi
  change ∏ j : Fin b.N, (1 + v i/√b.N * _) = (1:ℝ)
  simp [hz i (mem_range.mp hi)]

end Innovation
end Competing
