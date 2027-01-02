module
public import Solutions.Costs.Trees

/-! The paper's total variation distance and a uniform integer Lipschitz bound. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Filter Topology
namespace Competing
variable {d : ℕ} {x y : V d}

theorem tv_nonneg (x y : V d) : 0 ≤ tv x y := by
  unfold tv
  positivity

@[simp] theorem tv_self (x : V d) : tv x x = 0 := by simp [tv]

theorem tv_symm (x y : V d) : tv x y = tv y x := by simp only [tv,abs_sub_comm]

theorem tv_triangle (x y z : V d) : tv x z ≤ tv x y + tv y z := by
  unfold tv
  rw [← add_div, ← sum_add_distrib]
  exact div_le_div_of_nonneg_right (sum_le_sum fun i _ => abs_sub_le ..) (by norm_num)

theorem tv_norm (x y : V d) : ‖x-y‖ ≤ 2 * tv x y := by
  unfold tv
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  exact norm_le_l1 _

theorem tv_coord (x y : V d) (j : State d) : |x j - y j| ≤ 2 * tv x y :=
  (abs_coord (x-y) j).trans (tv_norm x y)

theorem tv_le_norm (x y : V d) : 2 * tv x y ≤ d * ‖x-y‖ := by
  unfold tv
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  simpa using (sum_le_sum (s := univ) fun i _ => abs_coord (x-y) i)

@[simp] theorem tv_zero : tv x y = 0 ↔ x = y := by
  refine ⟨fun h => sub_eq_zero.mp (norm_le_zero_iff.mp ?_),fun h => h ▸ tv_self _⟩
  simpa [h] using tv_norm x y

theorem tv_pos (h : x ≠ y) : 0 < tv x y :=
  (tv_nonneg x y).lt_of_ne (Ne.symm (mt tv_zero.mp h))

theorem tv_smul (a : ℝ) (x y : V d) : tv (y + a • (x-y)) y = |a| * tv x y := by
  simp only [tv,PiLp.add_apply,PiLp.smul_apply,PiLp.sub_apply,smul_eq_mul,
    add_sub_cancel_left,abs_mul,← mul_sum,mul_div_assoc']

theorem tv_continuous : Continuous (fun p : V d × V d => tv p.1 p.2) := by
  unfold tv
  fun_prop

theorem tendsto_tv {I : Type*} {l : Filter I} {f g : I → V d}
    (hf : Tendsto f l (𝓝 x)) (hg : Tendsto g l (𝓝 y)) :
    Tendsto (fun i => tv (f i) (g i)) l (𝓝 (tv x y)) :=
  by
    unfold tv
    apply Tendsto.div_const
    apply tendsto_finsetSum
    intro i _
    have hi : Continuous (fun p : V d => p i) := by fun_prop
    exact ((hi.tendsto x |>.comp hf).sub (hi.tendsto y |>.comp hg)).abs

theorem tendsto_tv_self {I : Type*} {l : Filter I} {f : I → V d}
    (hf : Tendsto f l (𝓝 x)) : Tendsto (fun i => tv (f i) x) l (𝓝 0) := by
  simpa only [tv_self] using tendsto_tv hf (tendsto_const_nhds (x := x))

def flowL (d : ℕ) : ℕ := 2 * d * (d + 2) * d + 1

theorem flowL_pos (d : ℕ) : 0 < (flowL d : ℝ) := by unfold flowL; positivity

theorem Arm.flow_bound {D : Arm d} (h : D.Stochastic) (q r : ℝ) (x y : V d) :
    tv (D.fluid q x) (D.fluid r y) ≤ flowL d * (|q-r| + tv x y) := by
  have hc : Support.costBound D.row ≤ d * 2 * (d + 2 : ℝ) := by
    unfold Support.costBound
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    simpa using (sum_le_sum (s := univ) fun i _ =>
      sum_le_sum (s := univ) fun a _ => (h.2 i a).norm_le)
  have hn : ‖D.fluid q x - D.fluid r y‖ ≤ d * 2 * (d + 2 : ℝ) * (2*(|q-r| + tv x y)) := by
    rw [fluid_weighted,fluid_weighted]
    exact (Support.weighted_diff ..).trans
      (mul_le_mul hc (by linarith [tv_norm x y,abs_nonneg (q-r)]) (by positivity) (by positivity))
  have hv := tv_le_norm (D.fluid q x) (D.fluid r y)
  unfold flowL
  push_cast
  linarith [mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg (α := ℝ) d),abs_nonneg (q-r),tv_nonneg x y]

theorem Arm.flow_lip {D : Arm d} (h : D.Stochastic) (q : ℝ) (x y : V d) :
    tv (D.fluid q x) (D.fluid q y) ≤ flowL d * tv x y := by
  simpa using flow_bound h q q x y

end Competing
