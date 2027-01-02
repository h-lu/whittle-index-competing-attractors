module
public import Solutions.Excursion.Worst

/-! Uniform bounds for single-date cost and for the drift of the
normalized count bias. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter Topology Finset Real
open scoped Classical
namespace Competing
open Support Candidate
variable {d : ℕ} {b : Budget} {C : Construction d} {ι : Initial d b} {h : Bias d}

namespace Construction

def K (C : Construction d) := 2 + |C.cycleCost| + ‖C.D.slack 0‖

theorem K_one (C : Construction d) : 1 ≤ C.K := by unfold K; linarith [abs_nonneg C.cycleCost,norm_nonneg (C.D.slack 0)]
theorem K_pos (C : Construction d) : 0 < C.K := one_pos.trans_le C.K_one
theorem cycle_le (C : Construction d) : C.cycleCost ≤ C.K := by
  unfold K; linarith [le_abs_self C.cycleCost,norm_nonneg (C.D.slack 0)]

theorem cost (hg : C.arm.good) {x a : Counts d} (hx : Feasible b x a) :
    C.D.countCost b x a ∈ Set.Icc 0 C.K := by
  have hf (i u) : 0 ≤ fraction b (x,a) i u := div_nonneg (Nat.cast_nonneg _) b.N_real.le
  rw [Arm.countCost_eq]
  refine ⟨sum_nonneg fun i _ => sum_nonneg fun u _ => mul_nonneg (hf i u)
    (Arm.slack_nonneg hg.1 hg.standard.2.1 ..),?_⟩
  calc
    _ ≤ ∑ i, ∑ u, fraction b (x,a) i u * C.K := by
      refine sum_le_sum fun i _ => sum_le_sum fun u _ => mul_le_mul_of_nonneg_left ?_ (hf i u)
      have hv := (norm_le_pi_norm (C.D.slack 0 i) u).trans (norm_le_pi_norm (C.D.slack 0) i)
      rw [Real.norm_eq_abs] at hv
      unfold K
      linarith [le_abs_self (C.D.slack 0 i u),abs_nonneg C.cycleCost]
    _ = C.K := by simp_rw [← sum_mul]; rw [fraction_total (z := (x,a)) hx,one_mul]

def avg (C : Construction d) (ι : Initial d b) := C.Vstar - C.D.wValue b ι
def coeff (C : Construction d) (ι : Initial d b) := C.cycleCost - C.avg ι
def wCost (C : Construction d) (i : Cell d b) := C.D.countCost b i.val (wCounts b i.val)

theorem wCost_eq (C : Construction d) (i : Cell d b) :
    C.wCost i = C.D.residualAt b.alpha 0 (Cell.pt i) := by
  simp only [wCost,Arm.countCost_eq,Arm.residualAt,Cell.pt,i.valid.fraction_eq]

theorem poisson.drift (hh : C.poisson ι h) (hD : C.D.Stochastic) (i : Cell d b) :
    Bias.grid b h i - (Arm.wChain hD b).T (Bias.grid b h) i = C.wCost i - C.avg ι := by
  unfold Bias.grid wCost avg
  have hv := hh.eq hD i
  unfold Bias.grid at hv
  linarith

theorem poisson.normal (hh : C.poisson ι h) (hs : ∃ i : Cell d b, C.base i) :
    (∃ i : Cell d b, C.base i ∧ Bias.grid b h i = 0) ∧
    ∀ i : Cell d b, C.base i → 0 ≤ Bias.grid b h i := by
  obtain ⟨x,hx,hz,hl⟩ := (poisson_iff.mp hh).2.2
  exact ⟨⟨x,hx.resolve_right (not_not.mpr hs),hz⟩,fun i hi => hl i (Or.inl hi)⟩

end Construction

theorem Candidate.transfer.coefficients (ht : transfer C) :
    ∀ᶠ b in budgets C.J.closed, ∀ ι : Initial d b,
      C.avg ι ∈ Set.Icc 0 C.K ∧ C.coeff ι ∈ Set.Icc ((C.cycleCost-1)/2) C.K := by
  obtain ⟨_,_,hh⟩ := ht.uniform_gap
  filter_upwards [hh.eventually] with b hb
  intro ι
  obtain ⟨h1,h2⟩ := (hb ι).2.2.2.2
  exact ⟨⟨by unfold Construction.avg;linarith,by unfold Construction.avg;linarith [C.cycle_le,ht.1.cycle]⟩,
    h1,h2.trans C.cycle_le⟩

theorem Construction.poisson.control (hg : C.arm.good) (hh : C.poisson ι h)
    (ha : C.avg ι ∈ Set.Icc 0 C.K) (i : Cell d b) :
    |Bias.grid b h i - (Arm.wChain hg.1 b).T (Bias.grid b h) i| ≤ C.K := by
  rw [hh.drift]
  have hc : C.wCost i ∈ Set.Icc 0 C.K := cost hg i.valid.wip_feasible
  exact abs_le.mpr (by constructor <;> linarith [ha.1,ha.2,hc.1,hc.2])

end Competing
