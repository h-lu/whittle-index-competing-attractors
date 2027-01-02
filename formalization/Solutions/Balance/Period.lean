module
public import Solutions.Balance.Orbit
public import Solutions.Balance.Lift

/-! Uniform cost estimates for a noisy period. No independence of the favorable event is required. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Filter Topology Real Function
open scoped Classical
namespace Competing
open Memory Colony Empirical
namespace Balance
open Support
variable {d : ℕ} {b : Budget} {C : Construction d} {c : V d} {m : Bool}
  {L e r : ℝ} {s i j : ℕ}

def multiplier (C : Construction d) (L : ℝ) := costBound (C.D.slack 0) * (1+L)^C.L

theorem multiplier_nonneg (hl : C.D.Lip L) : 0 ≤ multiplier C L :=
  mul_nonneg (costBound_nonneg _) (pow_nonneg (by linarith [hl.1]) _)

def fluct (C : Construction d) (m : Bool) (y : Cell d b) := C.wCost y - rate C m

theorem fluct_bound (hc : C.arm.good) (m : Bool) (y : Cell d b) : |fluct C m y| ≤ C.K := by
  have hv : C.wCost y ∈ Set.Icc 0 C.K := Construction.cost hc y.valid.wip_feasible
  have hr := rate_range C m
  unfold fluct;exact abs_le.mpr (by constructor <;> linarith [hr.1,hr.2,hv.1,hv.2])

theorem path (hc : Calendar.Prepared C) (hq : b.alpha ∈ C.J.closed)
    (hx : center C b.alpha c m) (hl : C.D.Lip L) (he : 0 ≤ e)
    (Y : ℕ → Cell d b) (h0 : ‖Cell.pt (Y 0)-c‖ ≤ e)
    (hy : ∀ j, j < C.L → ‖Cell.pt (Y (j+1)) - C.D.fluid b.alpha (Cell.pt (Y j))‖ ≤ e) :
    |∑ j ∈ range C.L, fluct C m (Y j)| ≤ C.L * (multiplier C L * e) := by
  let Z := fun j => C.D.residualAt b.alpha 0 ((C.D.fluid b.alpha)^[j] c)
  have hh : ∑ j ∈ range C.L, Z j = C.L * rate C m := period_cost hc hq hx
  simp only [fluct,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul]
  rw [← hh,← sum_sub_distrib]
  have hv (j) (hj : j ∈ range C.L) : |C.wCost (Y j) - Z j| ≤ multiplier C L * e := by
    rw [C.wCost_eq,multiplier,mul_assoc]
    exact (residual_bound ..).trans (mul_le_mul_of_nonneg_left
      (track hl he (fun i => Cell.pt (Y i)) h0 hy (mem_range.mp hj).le) (costBound_nonneg _))
  exact (abs_sum_le_sum_abs ..).trans ((sum_le_sum hv).trans_eq (by rw [sum_const,card_range,nsmul_eq_mul]))

variable {Ω : Type} {μ : Chance Ω} {Y : Ω → ℕ → Cell d b} {F : Ω → Prop}

def run (C : Construction d) (m : Bool) (μ : Chance Ω) (Y : Ω → ℕ → Cell d b) (i : ℕ) :=
  μ.E fun z => fluct C m (Y z i)

theorem run_bound (hc : C.arm.good) : |run C m μ Y i| ≤ C.K :=
  (μ.norm _).trans (μ.upper fun z => fluct_bound hc m (Y z i))

theorem block (hc : Calendar.Prepared C) (hq : b.alpha ∈ C.J.closed)
    (hx : center C b.alpha c m) (hl : C.D.Lip L) (he : 0 ≤ e)
    (hr : μ.pr F ≤ r)
    (h0 : ∀ z, ¬ F z → ‖Cell.pt (Y z s)-c‖ ≤ e)
    (hy : ∀ z, ¬ F z → ∀ j, j < C.L →
      ‖Cell.pt (Y z (s+(j+1))) - C.D.fluid b.alpha (Cell.pt (Y z (s+j)))‖ ≤ e) :
    |∑ j ∈ range C.L, run C m μ Y (s+j)| ≤ C.L * (multiplier C L * e + C.K * r) := by
  let A := multiplier C L * e
  have hn := mul_nonneg (multiplier_nonneg hl) he
  have hu (z) : |∑ j ∈ range C.L, fluct C m (Y z (s+j))| ≤
      C.L * (A + C.K * Chance.ind (F z)) := by
    by_cases hz : F z
    · rw [Chance.yes hz,mul_one]
      refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum (fun j _ =>
        fluct_bound hc.data.1 m (Y z (s+j)))).trans ?_)
      rw [sum_const,card_range,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hn) (Nat.cast_nonneg _)
    rw [Chance.no hz,mul_zero,add_zero]
    exact path hc hq hx hl he (fun j => Y z (s+j)) (by simpa using h0 z hz) (hy z hz)
  unfold run
  rw [← μ.sum _ (fun z j => fluct C m (Y z (s+j)))]
  refine (μ.norm _).trans ((μ.mono hu).trans ?_)
  rw [Chance.mul,Chance.add,Chance.const,Chance.mul]
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left hr C.K_pos.le)) (Nat.cast_nonneg _)

end Balance
end Competing
