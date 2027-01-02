module
public import Solutions.Comparison.Drift
public import Solutions.Comparison.Deficit

/-! Theorem 2.1, the policy comparison (2.6). -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Filter Topology Real
open scoped Classical
namespace Competing
open Support Comparison

theorem Arm.reward_size {d : ℕ} (D : Arm d) :
    ∃ M : ℝ, 0 < M ∧ ∀ i a, |D.r a i| ≤ M := by
  let s := ∑ i, ∑ a, |D.r a i|
  have h : 0 ≤ s := sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨1+s,by linarith,fun i a => ?_⟩
  exact ((single_le_sum (f := fun c => |D.r c i|) (fun _ _ => abs_nonneg _) (mem_univ a)).trans
    (single_le_sum (f := fun j => ∑ c, |D.r c j|)
      (fun _ _ => sum_nonneg fun _ _ => abs_nonneg _) (mem_univ i))).trans (lt_one_add s).le

theorem Arm.uniform_comparison {d : ℕ} {D : Arm d} (hD : D.Stochastic) (hR : D.Recurrent) :
    ∃ C : ℝ, 0 < C ∧ ∀ (b : Budget) (ι : Initial d b),
      0 ≤ D.lossOpt b ι ∧ D.lossOpt b ι ≤ C / √b.N := by
  obtain ⟨H,hH,ε,hε,hmin⟩ := Arm.common_power hD hR
  obtain ⟨M,hM,hr⟩ := D.reward_size
  have hd := hD.1
  have : Nonempty (State d) := ⟨⟨0,hd⟩⟩
  have hE : 0 < noise d := by unfold noise; positivity
  refine ⟨H * noise d / ε * (2*M) + 2*d*(2*M), by positivity, fun b ι =>
    ⟨(Arm.gap_bounds hD b ι).1, ?_⟩⟩
  obtain ⟨w,hw,hop⟩ := Arm.lp_attained hD hR
    (show b.alpha ∈ Set.Icc (0:ℝ) 1 from ⟨b.alpha_pos.le,b.alpha_lt.le⟩)
  obtain ⟨σ,hσ⟩ := Arm.feasible_implements hw
  choose a ha using rounded hw hσ
  obtain ⟨p,hp,hv⟩ := Arm.stationary_reward hD a ι
  have hu := (show D.upper (deterministic a) ι = _ from hv.limsup_eq).symm.trans_le
    (Arm.upper_le_hard hD _ ι)
  have he : (∑ x, p x * ∑ i, missing w x i) ≤ H * (noise d / √b.N) / ε :=
    (Arm.mixed hD σ).stationary_deficit hp (missing w)
      (missing_nonneg _) (missing_zero hw) (fun x => shock D x (a x))
      (fun x => shock_nonneg D x (a x)) (fun x => advance hD hw (ha x))
      (fun x => shock_bound hD x (a x)) hε (hmin σ)
  have hb := sum_le_sum (s := univ) fun x _ =>
    mul_le_mul_of_nonneg_left (reward_deficit hw (u := a x) (σ := σ) (ha x) hr) (hp.1 x)
  simp only [mul_sub,mul_add,sum_sub_distrib,sum_add_distrib,← mul_assoc (p _) _ (2*M),← sum_mul,
    hp.2.1,one_mul,hop] at hb
  unfold Arm.lossOpt
  refine (sub_le_sub le_rfl hu).trans (hb.trans ?_)
  rw [add_div]
  refine add_le_add ?_ (div_le_div_of_nonneg_left (by positivity) b.sqrt_pos (sqrt_le_N b))
  exact (mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ 2*M)).trans_eq (by ring)

theorem Solution.proves_rootComparison : Candidate.rootComparison :=
  fun _ _ h => Arm.uniform_comparison h.1 h.2.1

end Competing
