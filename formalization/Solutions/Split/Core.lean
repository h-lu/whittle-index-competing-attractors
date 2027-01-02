module
public import Solutions.Split.Tracking

/-! Maximize the corrected Bellman bias minus a fixed multiple of the
distance to the relaxed population target. Every maximizer lies in the
desired neighborhood for large sizes. Its bias is within a fixed constant
of the global maximum, uniformly over population size. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter Topology Finset Real
open scoped Classical
namespace Competing
open Comparison
variable {d : ℕ} {D : Arm d} {A : RationalArm d} {b : Budget}
  {B : Sizes} {q ν r : ℝ} {p : V d}

theorem RationalArm.good.equilibrium_limit (h : A.good) (hp : A.real.Fixed q p) (hB : along B q) :
    Tendsto (fun n => tv (A.real.equilibrium (B n).alpha) p) atTop (𝓝 0) := by
  have hq : q ∈ Set.Ioo (0:ℝ) 1 := ⟨hp.1,hp.2.1⟩
  rw [(h.fixed_iff hq p).mp hp]
  have hi (i : State d) :
      Tendsto (fun n => |A.real.equilibrium (B n).alpha i - A.real.equilibrium q i|)
        atTop (𝓝 0) := by
    have ht := ((h.piece_equilibrium i).1.continuousAt
      (isOpen_Ioo.mem_nhds hq)).tendsto.comp hB.2
    simpa only [Function.comp_def,sub_self,abs_zero] using
      (ht.sub (tendsto_const_nhds (x := A.real.equilibrium q i))).abs
  simpa [tv] using (tendsto_finsetSum univ fun i _ => hi i).div_const 2

namespace Arm

def PriceBias (D : Arm d) (ν : ℝ) (ι : Initial d b) (v : Pop d b → ℝ) :=
  ∀ x u, D.priceLoss ν ι + v x ≤ D.chargeCost ν x u + ∑ y, D.step x u y * v y

theorem PriceBias.core (hD : D.Standard) {ι : Initial d b} {v : Pop d b → ℝ}
    (hv : D.PriceBias ν ι v) {w : Occupation d} (hw : D.feasibleLP b.alpha w)
    {ε C L : ℝ} (he : 0 < ε) (hm : ∀ σ i j, ε ≤ (mixed hD.1 σ).P i j)
    (hc : ∀ (x : Pop d b) u, D.chargeCost ν x u ≤ C) (hl : 0 < L)
    (ht : C + L*(noise d / √b.N) < L*ε*r) :
    ∃ x : Pop d b, tv (Cell.pt (cellOf x)) (marg w) < r ∧ ∀ y, v y ≤ v x + L := by
  let z := fun x => v x - L * distance w x
  let x₀ : Pop d b := fun _ => ⟨0,hD.1.1⟩
  obtain ⟨x,_,hx⟩ := exists_max_image univ z ⟨x₀,mem_univ _⟩
  obtain ⟨u,hu⟩ := steer hD.1 hw hm x
  have hs (y) : v y ≤ z x + L * distance w y := sub_le_iff_le_add.mp (hx y (mem_univ _))
  have ha := sum_le_sum (s := univ) fun y _ => mul_le_mul_of_nonneg_left (hs y) (step_nonneg hD.1 x u y)
  simp only [mul_add,sum_add_distrib,← sum_mul,step_total hD.1,one_mul,
    mul_left_comm (D.step x u _) L,← mul_sum] at ha
  refine ⟨x,?_,fun y => (hs y).trans (add_le_add
    (sub_le_self _ (mul_nonneg hl.le (distance_nonneg w x)))
    (mul_le_of_le_one_right hl.le (distance_le hw y)))⟩
  rw [← distance_eq hw]
  apply lt_of_mul_lt_mul_left _ (mul_nonneg hl.le he.le)
  unfold z at ha
  linarith [hv x u,hc x u,(priceLoss_bounds hD ν ι).1,mul_le_mul_of_nonneg_left hu hl.le]

end Arm

theorem RationalArm.good.core (h : A.good) (hp : A.real.Fixed q p)
    (hB : along B q) (hr : 0 < r) (ν : ℝ) :
    ∃ L : ℝ, 0 < L ∧ ∀ᶠ n in atTop, ∀ ι : Initial d (B n), ∀ v,
      A.real.PriceBias ν ι v → ∃ x : Pop d (B n), tv (Cell.pt (cellOf x)) p < r ∧
        ∀ y, v y ≤ v x + L := by
  obtain ⟨ε,he,hm⟩ := h.pos.floor h.1
  obtain ⟨C,hc,hc'⟩ := Arm.chargeCost_upper h.standard ν
  let L := (C+1)/(ε*(r/2))
  have hl : 0 < L := by unfold L; positivity
  have hh : L*ε*(r/2) = C+1 := by rw [mul_assoc]; exact div_mul_cancel₀ _ (by positivity)
  have ht : Tendsto (fun n => C + L*(noise d / √(B n).N)) atTop (𝓝 C) := by
    simpa using (((Real.tendsto_sqrt_atTop.comp hB.N).const_div_atTop (noise d)).const_mul L).const_add C
  refine ⟨L,hl,?_⟩
  filter_upwards [ht.eventually (gt_mem_nhds
    (show C < L*ε*(r/2) by linarith)),(h.equilibrium_limit hp hB).eventually
    (gt_mem_nhds (half_pos hr))] with n hn he'
  intro ι v hv
  have hα : (B n).alpha ∈ Set.Ioo (0:ℝ) 1 := ⟨(B n).alpha_pos,(B n).alpha_lt⟩
  obtain ⟨x,hx,hy⟩ := hv.core h.standard (h.opt hα).1 he hm (hc' _) hl hn
  change tv (Cell.pt (cellOf x)) (A.real.equilibrium (B n).alpha) < r/2 at hx
  exact ⟨x,by linarith [tv_triangle (Cell.pt (cellOf x)) (A.real.equilibrium (B n).alpha) p],hy⟩

end Competing
