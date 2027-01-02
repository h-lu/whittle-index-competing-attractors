module
public import Solutions.Recovery.Poisson

/-! Exact performance difference under the labelled history law.
The corrector removes both the count bias and the single-arm price bias. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Filter Topology
open scoped Classical
namespace Competing
open Candidate
variable {d : ℕ} {D : Arm d} {b : Budget} {C : Construction d}
  {ι : Initial d b} {h : Bias d}

theorem Arm.expect_add {f g : Past d b → Pop d b → ℝ} (D : Arm d)
    (σ : Policy d b) (ι : Initial d b) (n : ℕ) :
    D.expect σ ι n (fun h x => f h x + g h x) =
      D.expect σ ι n f + D.expect σ ι n g := by
  have he := D.expect_sub (g := fun h x => f h x + g h x) (g' := g) σ ι n
  simp only [add_sub_cancel_right] at he
  exact (eq_sub_iff_add_eq.mp he).symm

theorem Arm.expect_abs (hD : D.Stochastic) (σ : Policy d b) (ι : Initial d b)
    (n : ℕ) {f : Past d b → Pop d b → ℝ} {k : ℝ} (h : ∀ a x, |f a x| ≤ k) :
    |D.expect σ ι n f| ≤ k :=
  abs_le.mpr ⟨(expect_const hD σ ι n (-k)).symm.trans_le
    (expect_mono hD σ ι n fun a x => (abs_le.mp (h a x)).1),
    (expect_mono hD σ ι n fun a x => (abs_le.mp (h a x)).2).trans_eq (expect_const hD σ ι n k)⟩

theorem Arm.end_effect (hD : D.Stochastic) (σ : Policy d b) (ι : Initial d b)
    (v : Pop d b → ℝ) :
    let f := fun n => D.expect σ ι n (fun _ x => v x)
    Tendsto (fun n => (f 0 - f n) / n) atTop (𝓝 0) := by
  let f := fun n => D.expect σ ι n (fun _ x => v x)
  have hf (n) : |f n| ≤ ‖v‖ := expect_abs hD σ ι n
    (fun _ x => by simpa using norm_le_pi_norm v x)
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_natCast_atTop_atTop.const_div_atTop (‖v‖+‖v‖)) (fun _ => norm_nonneg _) (fun n => ?_)
  rw [Real.norm_eq_abs,abs_div,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]
  exact div_le_div_of_nonneg_right ((abs_sub _ _).trans (add_le_add (hf 0) (hf n))) (by positivity)

namespace Construction
def corrector (C : Construction d) (h : Bias d) (x : Pop d b) :=
  h (counts x) - C.D.averageBias 0 x

theorem advantage_eq (ha : C.arm.good) (hp : prices C) (ι : Initial d b)
    (h : Bias d) (x : Pop d b) (a : Move b) :
    C.advantage ι h (counts x) (activeCounts x a) =
      C.D.reward x a - C.D.wValue b ι +
        (C.corrector h x - ∑ y, C.D.step x a y * C.corrector h y) := by
  have hc : C.D.countCost b (counts x) (activeCounts x a) = C.D.chargeCost 0 x a :=
    C.D.countCost_eq b _ _
  rw [advantage,Arm.pushBias_step,hc,Arm.chargeCost_eq ha.1,hp.2.2.2.1]
  simp only [corrector,mul_sub,sum_sub_distrib]
  ring

theorem mean_advantage (ha : C.arm.good) (hp : prices C) (ι : Initial d b)
    (h : Bias d) (σ : Policy d b) (n : ℕ) :
    let f := fun k => C.D.expect σ ι k (fun _ x => C.corrector h x)
    C.D.expect σ ι n (fun past x =>
      ∑ a, (σ past x a).toReal * C.advantage ι h (counts x) (activeCounts x a)) =
      C.D.meanReward σ ι n - C.D.wValue b ι + (f n - f (n+1)) := by
  dsimp only
  simp only [advantage_eq ha hp,mul_add,mul_sub,sum_add_distrib,sum_sub_distrib,pmf_const]
  rw [Arm.expect_add,Arm.expect_sub,Arm.expect_const ha.1,Arm.expect_sub,Arm.expect_succ]
  rfl

theorem advantage_sum (ha : C.arm.good) (hp : prices C) (ι : Initial d b)
    (h : Bias d) (σ : Policy d b) {n : ℕ} (hn : 0 < n) :
    let f := fun k => C.D.expect σ ι k (fun _ x => C.corrector h x)
    C.advantageAverage ι h σ n =
      C.D.cesaro σ ι n + ((f 0 - f n)/n - C.D.wValue b ι) := by
  simp only [advantageAverage,mean_advantage ha hp,sum_add_distrib,Arm.cesaro]
  rw [sum_range_sub' (fun k => C.D.expect σ ι k (fun _ x => C.corrector h x)),
    sum_sub_distrib,sum_const,card_range,nsmul_eq_mul]
  field_simp
  ring

theorem performance_eq (ha : C.arm.good) (hp : prices C) (ι : Initial d b)
    (h : Bias d) (σ : Policy d b) :
    C.D.upper σ ι - C.D.wValue b ι = limsup (C.advantageAverage ι h σ) atTop := by
  let f := fun k => C.D.expect σ ι k (fun _ x => C.corrector h x)
  let g := fun n : ℕ => (f 0 - f n)/n - C.D.wValue b ι
  have hg : Tendsto g atTop (𝓝 (-C.D.wValue b ι)) := by
    simpa only [zero_sub] using (Arm.end_effect ha.1 σ ι (C.corrector h)).sub_const (C.D.wValue b ι)
  have he : C.advantageAverage ι h σ =ᶠ[atTop] C.D.cesaro σ ι + g :=
    (eventually_gt_atTop 0).mono fun _ hn => advantage_sum ha hp ι h σ hn
  obtain ⟨hu,hl⟩ := Arm.cesaro_bounded ha.1 σ ι
  rw [limsup_congr he,sub_eq_add_neg,Arm.upper]
  exact le_antisymm (by
    simpa only [hg.liminf_eq] using le_limsup_add hu hl.isCoboundedUnder_le
      hg.isBoundedUnder_le hg.isBoundedUnder_ge) (by
    simpa only [hg.limsup_eq] using limsup_add_le hl hu hg.isBoundedUnder_ge.isCoboundedUnder_le
      hg.isBoundedUnder_le)

end Construction

theorem Candidate.prices.performance (hp : prices C) (ha : C.arm.good) : Candidate.performance C :=
  fun _ _ ι => ⟨Construction.poisson_exists ha hp ι,fun h _ => Construction.performance_eq ha hp ι h⟩

end Competing
