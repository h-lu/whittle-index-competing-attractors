module
public import Solutions.Excursion.Stopped

/-! Along a costly start, the chain stopped at the fixed ball still
tracks the mean orbit over each fixed finite horizon. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter Topology Finset Real
open scoped Classical
namespace Competing
open Candidate Support
variable {d : ℕ} {C : Construction d} {b : Budget} {ε : ℝ} {D : Arm d}

theorem Arm.osc_residual (D : Arm d) (S : Set ℝ) (hs : IsCompact S) (he : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ ∀ q ∈ S, ∀ x y, simplex x → simplex y → tv x y < r →
      |D.residualAt q 0 x - D.residualAt q 0 y| ≤ ε := by
  obtain ⟨r,hr,hh⟩ := Metric.uniformContinuousOn_iff.mp
    ((hs.prod (simplex_compact d)).uniformContinuousOn_of_continuous
      (D.residual_continuous 0).continuousOn) ε he
  refine ⟨_,half_pos hr,fun q hq x y hx hy hxy => ?_⟩
  rw [← Real.dist_eq]
  apply le_of_lt (hh (q,x) ⟨hq,hx⟩ (q,y) ⟨hq,hy⟩ ?_)
  rw [Prod.dist_eq,dist_self,dist_eq_norm]
  exact max_lt hr ((tv_norm x y).trans_lt (by linarith))

namespace Construction

def stop (C : Construction d) (hD : C.D.Stochastic) (b : Budget) :=
  (Arm.wChain hD b).stopped C.base

def localCost (C : Construction d) (x : Cell d b) :=
  if C.base x then (0:ℝ) else C.wCost x - C.cycleCost

def corrected (C : Construction d) (hD : C.D.Stochastic) (ι : Initial d b) (h : Bias d) :=
  Bias.grid b h - C.coeff ι • (C.wait hD : Cell d b → ℝ)

theorem poisson.correct (hD : C.D.Stochastic) {ι : Initial d b} {h : Bias d}
    (hh : C.poisson ι h) (hs : (Arm.wChain hD b).absorbing C.base) :
    C.corrected hD ι h - (C.stop hD b).T (C.corrected hD ι h) = C.localCost := by
  ext i
  have hv := hs.stopped_drift i
  rw [FinChain.stopped_T,FinChain.miss] at hv
  rw [Pi.sub_apply,stop,FinChain.stopped_T,localCost]
  split
  · exact sub_self _
  next hi =>
    rw [ite_eq_right hi,ite_eq_right hi] at hv
    simp only [corrected,map_sub,map_smul,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,coeff]
    change C.wait hD i - (Arm.wChain hD b).T (C.wait hD) i = 1 at hv
    linarith [hh.drift hD i,congrArg ((C.cycleCost - C.avg ι)*·) hv]

theorem localCost_bound (ht : transfer C) (i : Cell d b) :
    |C.localCost i| ≤ C.K := by
  rw [localCost]
  split
  · rw [abs_zero];exact C.K_pos.le
  have hv : C.wCost i ∈ Set.Icc 0 C.K := cost ht.1.1 i.valid.wip_feasible
  exact abs_le.mpr (by constructor <;> linarith [hv.1,hv.2,C.cycle_le,ht.1.cycle])

end Construction

theorem Candidate.regions.stopped_track (hr : regions C) (ht : transfer C) (k : ℕ)
    (he : 0 < ε) :
    ∃ c, 0 < c ∧ ∀ᶠ b in budgets C.J.closed, ∀ x : Cell d b, C.costly x → ∀ j ≤ k,
      (C.stop ht.1.1.1 b).inside j x (fun i =>
        ¬C.base i ∧ Cell.near ((C.D.fluid b.alpha)^[j] (Cell.pt x)) ε i) (b.decay c) := by
  obtain ⟨r,hr',_,hs⟩ := hr.margin ht.1.1.1
  obtain ⟨c,hc,hh⟩ := Arm.w_track ht.1.1.1 C.J.closed k (lt_min hr' he)
  refine ⟨_,half_pos hc,?_⟩
  filter_upwards [hh,budgets.quota C.J.closed,budgets.absorb C.J.closed hc (1+k)]
    with b hb hq hu
  intro x hx j hj
  have hv (n) (hn : n ≤ k) (i : Cell d b)
      (hi : Cell.near ((C.D.fluid b.alpha)^[n] (Cell.pt x)) (min r ε) i) : ¬C.base i :=
    fun hy => (hs _ hq _ hx n _ hy).not_gt (lt_of_lt_of_le hi (min_le_left ..))
  have hh' := (hb x j hj).stopped (B := C.base) (a := b.decay c)
    (fun n hn => (hb x n (hn.le.trans hj)).mono (hv n (hn.le.trans hj)) le_rfl)
  exact hh'.mono (fun i hi => ⟨hv j hj i hi,lt_of_lt_of_le hi (min_le_right ..)⟩)
    (by linarith [mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr hj) (b.decay_pos c).le])

end Competing
