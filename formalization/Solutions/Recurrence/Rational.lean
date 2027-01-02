module
public import Solutions.Recurrence.Frame
public import Solutions.Optimizer.Rational

/-! An isolated periodic point on finitely many rational branches is
rational. Interpolate towards a rational linear retraction. Equalities
are preserved exactly, and finitely many strict inequalities persist. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Function Filter Topology
namespace Competing
variable {d : ℕ} {x : V d} {A : RationalArm d}

namespace Retract
variable (L : ℝ →ₗ[ℚ] ℚ)

def tilt (n : ℕ) : ℝ →ₗ[ℚ] ℝ :=
  LinearMap.id + meshError n • ((Algebra.linearMap ℚ ℝ).comp L - LinearMap.id)

theorem tilt_apply (n : ℕ) (t : ℝ) : tilt L n t = t + meshError n * (L t - t) := by
  simp [tilt]

def point (n : ℕ) (x : V d) : V d := vec fun i => tilt L n (x i)

@[simp] theorem point_apply (n : ℕ) (x : V d) (i : State d) : point L n x i = tilt L n (x i) := rfl

theorem approx (t : ℝ) : Tendsto (fun n => tilt L n t) atTop (𝓝 t) := by
  simp only [tilt_apply]
  simpa using (meshError_tendsto.mul_const ((L t : ℝ)-t)).const_add t

theorem order {s t : ℝ} (h : s ≤ t) :
    ∀ᶠ n in atTop, tilt L n s ≤ tilt L n t := by
  rcases h.eq_or_lt with he|he
  · simp [he]
  obtain ⟨u,hs,ht⟩ := exists_between he
  filter_upwards [(approx L s).eventually (gt_mem_nhds hs),
    (approx L t).eventually (lt_mem_nhds ht)] with n hn hm
  exact le_trans (le_of_lt hn) (le_of_lt hm)

theorem close (x : V d) : Tendsto (fun n => tv (point L n x) x) atTop (𝓝 0) := by
  have h : Tendsto (fun n => tv (point L n x) x) atTop (𝓝 (tv x x)) := by
    unfold tv
    apply Tendsto.div_const
    exact tendsto_finsetSum _ (fun i _ => ((approx L (x i)).sub_const (x i)).abs)
  simpa using h

variable {L} (hL : ∀ z : ℚ, L z = z)
include hL

theorem fix (n : ℕ) (z : ℚ) : tilt L n z = z := by simp [tilt_apply,hL]

theorem valid (hx : simplex x) : ∀ᶠ n in atTop, simplex (point L n x) := by
  have h : ∀ᶠ n in atTop, ∀ i, tilt L n 0 ≤ tilt L n (x i) :=
    eventually_all.mpr fun i => order L (hx.1 i)
  filter_upwards [h] with n hn
  refine ⟨by simpa using hn,?_⟩
  unfold mass
  simp only [point_apply]
  rw [← map_sum,← mass,hx.2]
  simpa using fix hL n 1

theorem cut {i : State d} {q : ℚ} (hi : Straddles q x i) :
    ∀ᶠ n in atTop, Straddles q (point L n x) i := by
  filter_upwards [order L hi.1,order L hi.2] with n h₁ h₂
  simpa only [Straddles,before,through,point_apply,← map_sum,fix hL] using And.intro h₁ h₂

theorem step (A : RationalArm d) (hx : simplex x) {q : ℚ} (hq : (q:ℝ) ∈ Set.Icc 0 1) :
    ∀ᶠ n in atTop, A.real.fluid q (point L n x) = point L n (A.real.fluid q x) := by
  obtain ⟨i,hi⟩ := straddles_exists hx hq.1 hq.2
  filter_upwards [valid hL hx,cut hL hi] with n hn hc
  have hv (j : State d) : Arm.allocation q (point L n x) j = tilt L n (Arm.allocation q x j) := by
    rw [hc.formula hn,hi.formula hx]
    split_ifs <;> simp only [map_add,map_zero,map_sub,fix hL,before,map_sum,point_apply]
  ext j
  rw [Arm.fluid_apply,point_apply,Arm.fluid_apply,map_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [map_sum]
  refine sum_congr rfl fun a _ => ?_
  have hz : z q (point L n x) k a = tilt L n (z q x k a) := by
    cases a <;> simp [z,hv]
  rw [hz,mul_comm,mul_comm (z _ _ _ _)]
  change (A.transition a k j : ℝ) * _ = tilt L n ((A.transition a k j : ℝ) * _)
  rw [← Rat.smul_def,← Rat.smul_def,map_smul]

theorem iter (hD : A.real.Stochastic) (hx : simplex x) {q : ℚ} (hq : (q:ℝ) ∈ Set.Icc 0 1)
    (k : ℕ) : ∀ᶠ n in atTop, (A.real.fluid q)^[k] (point L n x) =
      point L n ((A.real.fluid q)^[k] x) := by
  induction k with
  | zero => exact .of_forall fun _ => rfl
  | succ k ih =>
    filter_upwards [ih,step hL A (Arm.iter_simplex hD q hx k) hq] with n hn hs
    rw [iterate_succ_apply',iterate_succ_apply',hn,hs]

end Retract

theorem RationalArm.rational_site (hD : A.real.Stochastic) {q : ℚ} (hq : (q:ℝ) ∈ Set.Icc 0 1)
    (h : A.real.finiteChain q) (hx : A.real.chain q x) : ∃ y : QVec d, x = realVec y := by
  obtain ⟨L,hL⟩ := rat_retraction
  obtain ⟨δ,hδ,hs⟩ := finite_sep h
  obtain ⟨k,hk⟩ := h.period hD hx
  obtain ⟨n,hv,he,ht⟩ := ((Retract.valid hL hx.1).and ((Retract.iter hL hD hx.1 hq k).and
    ((Retract.close L x).eventually (gt_mem_nhds hδ)))).exists
  rw [hk.2.2.1] at he
  obtain ⟨_,hp⟩ := Arm.period_of_return hv hk.2.1 he
  have heq : Retract.point L n x = x :=
    by_contra fun hne => (hs _ (hp.chain hD) _ hx hne).not_ge (le_of_lt ht)
  refine ⟨fun i => L (x i),?_⟩
  ext i
  have hi : Retract.tilt L n (x i) = x i := congrArg (fun z : V d => z i) heq
  rw [Retract.tilt_apply,add_eq_left] at hi
  exact (sub_eq_zero.mp ((mul_eq_zero.mp hi).resolve_left (meshError_pos n).ne')).symm

end Competing
