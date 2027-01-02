module
public import Solutions.Orbits
public import Solutions.Optimizer.Unique

/-! Slack accounting on an individual trajectory and around a whole orbit. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset
open scoped Classical
namespace Competing
open Support
variable {d : ℕ} {x : V d} {q ν : ℝ} {D : Arm d} {E : Orbit d}

theorem z_quota (hq : q ∈ Set.Icc (0:ℝ) 1) (hx : simplex x) :
    ∑ i, z q x i true = q := by
  obtain ⟨_,hu⟩ := straddles_exists hx hq.1 hq.2
  exact hu.total hx

namespace Arm

def residualAt (D : Arm d) (q ν : ℝ) (x : V d) :=
  ∑ i, ∑ a, z q x i a * D.slack ν i a

theorem residualAt_nonneg (hS : D.Standard) (q ν : ℝ) (hx : simplex x) :
    0 ≤ D.residualAt q ν x :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    mul_nonneg (priority_pos hx _ _ _) (slack_nonneg hS.1 hS.2.1 ..)

theorem tight_of_zero (hS : D.Standard) (hx : simplex x) (he : D.residualAt q ν x = 0) :
    D.Tight ν (z q x) := by
  intro i a hp
  have h (i a) := mul_nonneg (priority_pos hx q i a) (slack_nonneg hS.1 hS.2.1 ν i a)
  have hi := (sum_eq_zero_iff_of_nonneg fun i _ => sum_nonneg (fun a _ => h i a)).mp he i
    (mem_univ _)
  have ha := (sum_eq_zero_iff_of_nonneg fun a _ => h i a).mp hi a (mem_univ _)
  exact (mul_eq_zero.mp ha).resolve_left hp.ne'

theorem z_dot (D : Arm d) (q : ℝ) (x h : V d) :
    ∑ i, ∑ a, z q x i a * dot (D.row i a) h = dot (D.fluid q x) h := by
  simp only [dot,fluid_apply,sum_mul,row_apply,mul_assoc,mul_sum]
  rw [sum_comm (f := fun j i => ∑ a, z q x i a * (D.P a i j * h j))]
  exact sum_congr rfl fun _ _ => sum_comm

theorem residualAt_eq (D : Arm d) (hq : q ∈ Set.Icc (0:ℝ) 1) (ν : ℝ) (hx : simplex x) :
    D.residualAt q ν x = (D.gh ν).1 + ν*q - D.priorityReward q x +
      (dot x (D.gh ν).2 - dot (D.fluid q x) (D.gh ν).2) := by
  have hb : ∑ i, ∑ a, z q x i a * bit a = q := by
    simpa [Fintype.sum_bool,bit] using z_quota hq hx
  have ha : ∑ i, ∑ a, z q x i a * (ν * bit a) = ν * q := by
    conv_rhs => rw [← hb]
    simp only [mul_sum,mul_left_comm]
  have hg : ∑ i, ∑ a, z q x i a * (D.gh ν).1 = (D.gh ν).1 := by
    simp only [← sum_mul,priority_total hx q,one_mul]
  have hh : ∑ i, ∑ a, z q x i a * (D.gh ν).2 i = dot x (D.gh ν).2 := by
    simp only [← sum_mul,priority_sum,dot]
  rw [← priority_payoff]
  simp only [residualAt,slack,charged,mul_sub,mul_add,sum_add_distrib,
    sum_sub_distrib,payoffLP,ha,hg,hh,z_dot]
  ring

theorem orbit.sum_residual (h : D.orbit q E) (hD : D.Stochastic) (hq : q ∈ Set.Icc (0:ℝ) 1)
    (hν : D.relaxed q = (D.gh ν).1 + ν*q) :
    ∑ x ∈ E, D.residualAt q ν x = E.card * D.orbitLoss q E := by
  have hc : (E.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (card_pos.mpr h.nonempty).ne'
  have he (x) (hx : x ∈ E) := D.residualAt_eq hq ν (h.periodic hD hx).1
  rw [sum_congr rfl he, sum_add_distrib,sum_sub_distrib,sum_sub_distrib,
    h.sum_shift hD (fun y => dot y (D.gh ν).2),sub_self,add_zero, sum_const,nsmul_eq_mul,
    orbitLoss, hν, mul_sub,mul_div_cancel₀ _ hc]

theorem orbit.loss_le_zero_tight (h : D.orbit q E) (hS : D.Standard)
    (hq : q ∈ Set.Icc (0:ℝ) 1) (hν : D.relaxed q = (D.gh ν).1 + ν*q)
    (hl : D.orbitLoss q E ≤ 0) {x} (hx : x ∈ E) : D.Tight ν (z q x) := by
  have hp (y) (hy : y ∈ E) := residualAt_nonneg hS q ν (h.periodic hS.1 hy).1
  apply tight_of_zero hS (h.periodic hS.1 hx).1
  refine le_antisymm ((single_le_sum hp hx).trans ?_) (hp x hx)
  rw [h.sum_residual hS.1 hq hν]
  exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hl

end Arm
end Competing
