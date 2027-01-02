module
public import Solutions.Passage.Compression

/-! Tolerance for the grid kernel, including the perturbation off the
parameter interval. These estimates apply to the actual implemented quota. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Real
namespace Competing
variable {d n : ℕ} {D : Arm d} {b : Budget} {q γ τ η δ : ℝ} {x y : V d}

theorem simplex.roundCell (hx : simplex x) (b : Budget) :
    ∃ m : Cell d b, tv x (Cell.pt m) ≤ d / (b.N:ℝ) := by
  obtain ⟨m,hm,he⟩ := hx.grid b
  exact ⟨⟨m,mem_countSet.mpr hm⟩,by rw [tv_symm]; exact he⟩

def horizon (b : Budget) (γ : ℝ) := ⌊exp (γ * b.N)⌋₊

theorem horizon_le (b : Budget) (γ : ℝ) : (horizon b γ:ℝ) ≤ exp (γ*b.N) :=
  Nat.floor_le (exp_pos _).le

theorem le_horizon (h : n ≤ γ*b.N) : n ≤ horizon b γ :=
  Nat.le_floor ((h.trans (le_add_of_nonneg_right one_pos.le)).trans (add_one_le_exp _))

namespace Arm

structure Accurate (D : Arm d) (b : Budget) (δ τ : ℝ) : Prop where
  pos : 0 < δ
  mod : D.stepMod * √(δ+2*(d/(b.N:ℝ))) ≤ τ/4
  log : (D.stepConstant + d + 1)*Real.log (b.N+1:ℝ)/b.N ≤ τ/4

theorem wChain_pos (hD : D.Stochastic) (hP : D.positive) (x y : Cell d b) :
    0 < (wChain hD b).P x y := (count_estimate hD hP x.valid y.valid).1

namespace Accurate
variable (h : D.Accurate b δ τ)
include h

theorem kernel (hD : D.Stochastic) (hP : D.positive)
    (hq : |b.alpha-q| < δ) (hx : simplex x) (hy : simplex y)
    {m l : Cell d b} (hm : tv x (Cell.pt m) ≤ d/(b.N:ℝ)) (hl : tv y (Cell.pt l) ≤ d/(b.N:ℝ)) :
    |-(Real.log ((wChain hD b).P m l))/b.N - D.oneCost q x y| ≤ τ/2 := by
  have hc : |-(Real.log ((wChain hD b).P m l))/b.N -
      D.oneCost b.alpha (Cell.pt m) (Cell.pt l)| ≤
      D.stepConstant * Real.log (b.N+1:ℝ)/b.N :=
    (count_estimate hD hP m.valid l.valid).2
  have hg : 0 ≤ Real.log (b.N+1:ℝ) := log_nonneg (by linarith [b.one_le])
  have hh := hc.trans ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (by linarith [Nat.cast_nonneg (α := ℝ) d] :
      D.stepConstant ≤ D.stepConstant + d + 1) hg) b.N_real.le).trans h.log)
  have hd : changeSize b.alpha q (Cell.pt m) (Cell.pt l) x y ≤ δ+2*(d/(b.N:ℝ)) := by
    unfold changeSize
    rw [tv_symm (Cell.pt m),tv_symm (Cell.pt l)]
    linarith
  have he := (oneCost_mod hD hP b.alpha q m.simplex l.simplex hx hy).trans
    ((mul_le_mul_of_nonneg_left (sqrt_le_sqrt hd) (stepMod_nonneg hP)).trans h.mod)
  exact (abs_sub_le _ (D.oneCost b.alpha (Cell.pt m) (Cell.pt l)) _).trans (by linarith)

theorem factor (hP : D.positive) (hg : γ ≤ τ/4) {t : ℕ} (ht : t ≤ horizon b γ) :
    (t:ℝ) * Fintype.card (Cell d b) ≤ exp (b.N*(τ/2)) := by
  have hc : (Fintype.card (Cell d b):ℝ) ≤ exp (d * Real.log (b.N+1:ℝ)) := by
    rw [exp_nat_mul,exp_log (by positivity)]
    exact_mod_cast Cell.card_le d b
  have ht' : (t:ℝ) ≤ exp (γ*b.N) := (Nat.cast_le.mpr ht).trans (horizon_le ..)
  refine (mul_le_mul ht' hc (by positivity) (exp_pos _).le).trans ?_
  rw [← exp_add,exp_le_exp]
  have hl := (div_le_iff₀ b.N_real).mp h.log
  have hp := mul_le_mul_of_nonneg_right (show (d:ℝ) ≤ D.stepConstant+d+1 by
    linarith [stepConstant_pos hP]) (show 0 ≤ Real.log (b.N+1:ℝ) from
      log_nonneg (by linarith [b.one_le]))
  linarith [mul_le_mul_of_nonneg_right hg b.N_real.le]

theorem extra (hP : D.positive) (hg₀ : 0 < γ) (hg : γ ≤ τ/4) :
    (horizon b γ:ℝ)+1 ≤ exp (b.N*(τ/2)) := by
  have hv := horizon_le b γ
  have ht := (div_le_iff₀ b.N_real).mp h.log
  have hl := mul_le_mul_of_nonneg_right (show (1:ℝ) ≤ D.stepConstant+d+1 by
    linarith [stepConstant_pos hP,Nat.cast_nonneg (α := ℝ) d])
    (show 0 ≤ Real.log (b.N+1:ℝ) from log_nonneg (by linarith [b.one_le]))
  refine le_trans (b := exp (γ*b.N) * exp (Real.log (b.N+1:ℝ))) ?_ ?_
  · rw [exp_log (by positivity)]
    have ha : 1 ≤ exp (γ*b.N) := one_le_exp_iff.mpr (by positivity)
    nlinarith [b.one_le]
  · rw [← exp_add,exp_le_exp]
    linarith [mul_le_mul_of_nonneg_right hg b.N_real.le]

end Accurate
end Arm
end Competing
