module
public import Solutions.Selection.Mean

/-! Smooth the reward over one common multiple of the cycle lengths.
This avoids a passage to subsequential limits of probability measures. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Filter Function Topology Real
open scoped Classical NNReal
namespace Competing
open Comparison
variable {d : ℕ} {D : Arm d} {b : Budget} {B : Sizes} {q : ℝ} {x : V d} {m : ℕ} {E : Orbit d}

theorem limit_abs {f g : ℕ → ℝ} (hg : Tendsto g atTop (𝓝 0))
    (h : ∀ n, |f n| ≤ g n) : Tendsto f atTop (𝓝 0) := by
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le (show Tendsto (fun n => -g n) atTop (𝓝 0) by simpa using hg.neg) hg
    (fun n => (abs_le.mp (h n)).1) (fun n => (abs_le.mp (h n)).2)

namespace Arm

theorem orbit.sum_iters (hE : D.orbit q E) (hD : D.Stochastic) (hx : x ∈ E)
    (f : V d → ℝ) (k : ℕ) :
    ∑ i ∈ range (E.card*k), f ((D.fluid q)^[i] x) = k * ∑ y ∈ E, f y := by
  have hp := hE.periodic hD hx
  have hi : Set.InjOn (fun i => (D.fluid q)^[i] x) ↑(range E.card) := by
    apply iterate_injOn_Iio_minimalPeriod.mono
    intro i hj
    rw [Set.mem_Iio,(period_iff.mp hp).2.2]
    exact mem_range.mp hj
  have he : ∑ i ∈ range E.card, f ((D.fluid q)^[i] x) = ∑ y ∈ E, f y := by
    conv_rhs => rw [← hE.sites_of_mem hD hx,sites,sum_image hi]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ,Nat.add_comm,sum_range_add,he]
    simp_rw [Nat.add_comm E.card,iterate_add_apply,hp.2.2.1]
    rw [ih,Nat.cast_add,Nat.cast_one]
    ring

def smoothLoss (D : Arm d) (q : ℝ) (m : ℕ) (x : V d) := D.relaxed q -
  (∑ i ∈ range m, D.priorityReward q ((D.fluid q)^[i] x)) / m

theorem smooth_continuous (D : Arm d) (q : ℝ) (m : ℕ) : Continuous (D.smoothLoss q m) := by
  obtain ⟨_,hL⟩ := D.lip
  exact continuous_const.sub ((continuous_finsetSum _ fun i _ =>
    (hL.pay q).continuous.comp ((D.fluid_continuous q).iterate i)).div_const _)

theorem orbit.smooth (hE : D.orbit q E) (hD : D.Stochastic) (hx : x ∈ E)
    (hm : 0 < m) (hd : E.card ∣ m) : D.smoothLoss q m x = D.orbitLoss q E := by
  obtain ⟨k,rfl⟩ := hd
  have hk : (k:ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_of_mul_pos_left hm).ne'
  rw [smoothLoss,orbitLoss,hE.sum_iters hD hx,Nat.cast_mul,mul_comm (E.card:ℝ),
    mul_div_mul_left _ _ hk]

theorem finiteChain.smooth (h : D.finiteChain q) (hD : D.Stochastic) :
    ∃ m : ℕ, 0 < m ∧ ∀ E, D.orbit q E → ∀ x ∈ E, D.smoothLoss q m x = D.orbitLoss q E := by
  have hl := h.orbits hD
  let m := ∏ E ∈ hl.toFinset, E.card
  have hm : 0 < m := prod_pos fun E he => card_pos.mpr (show D.orbit q E from
    hl.mem_toFinset.mp he).nonempty
  exact ⟨m,hm,fun E hE _ hx => hE.smooth hD hx hm
    (dvd_prod_of_mem Finset.card (hl.mem_toFinset.mpr hE))⟩

variable (hD : D.Stochastic) (hB : along B q) (ι : (n : ℕ) → Initial d (B n))
include hD hB

theorem mean_iter {f : V d → ℝ} {K : ℝ≥0} (hf : LipschitzWith K f) (i : ℕ) :
    Tendsto (fun n => D.mean (ι n) (fun x => f ((D.fluid q)^[i] x)) - D.mean (ι n) f)
      atTop (𝓝 0) := by
  obtain ⟨L,hL⟩ := D.lip
  induction i with
  | zero => simp
  | succ i ih =>
    let g := f ∘ (D.fluid q)^[i]
    have hg := hf.comp ((hL.flow q).iterate i)
    have ht {K' : ℝ≥0} (h' : LipschitzWith K' g) : Tendsto (fun n => D.mean (ι n) (fun x => g (D.fluid q x)) - D.mean (ι n) g)
        atTop (𝓝 0) := by
      have h1 := Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hB.1)
      have h2 := ((tendsto_const_nhds (x := q)).sub hB.2).abs.const_mul L
      have h3 := (h2.add (h1.const_div_atTop (noise d))).const_mul
        (K' : ℝ)
      simp only [sub_self,abs_zero,mul_zero,add_zero] at h3
      exact limit_abs h3 fun n => invariant_error hD (ι n) q h' hL
    simpa only [g,comp_def,iterate_succ_apply,sub_add_sub_cancel,add_zero] using (ht hg).add ih

theorem mean_priority :
    Tendsto (fun n => D.mean (ι n) (D.priorityReward q) - D.wValue (B n) (ι n))
      atTop (𝓝 0) := by
  obtain ⟨L,hL⟩ := D.lip
  have h2 := ((tendsto_const_nhds (x := q)).sub hB.2).abs.const_mul L
  simp only [sub_self,abs_zero,mul_zero] at h2
  refine limit_abs h2 fun n => ?_
  rw [← mean_reward hD,mean_sub,mean]
  have hs := atom_balanced hD (ι n)
  exact mean_abs_le hs.1 hs.2.1 fun x => by simpa using hL.reward q (B n).alpha (Cell.pt x) (Cell.pt x)

theorem smooth_mean (hR : D.Recurrent) (hq : q ∈ Set.Icc (0:ℝ) 1) (hm : 0 < m) :
    Tendsto (fun n => D.gap (B n) (ι n) - D.mean (ι n) (D.smoothLoss q m))
      atTop (𝓝 0) := by
  obtain ⟨L,hL⟩ := D.lip
  let r := D.priorityReward q
  let f (i : ℕ) (x : V d) := r ((D.fluid q)^[i] x)
  let g (x) := (∑ i ∈ range m, f i x) / m
  have ht (i : ℕ) :
      Tendsto (fun n => D.mean (ι n) (f i) - D.wValue (B n) (ι n)) atTop (𝓝 0) := by
    simpa only [f,r,sub_add_sub_cancel,add_zero] using
      (mean_iter hD hB ι (hL.pay q) i).add (mean_priority hD hB ι)
  have hh := (tendsto_finsetSum (range m) (fun i _ => ht i)).div_const (m:ℝ)
  simp only [sum_const_zero,zero_div] at hh
  have h1 := (hard_tendsto hD hR hq hB ι).sub (tendsto_const_nhds (x := D.relaxed q))
  have h2 := h1.add hh
  rw [sub_self,zero_add] at h2
  refine h2.congr fun n => ?_
  have h0 : (m:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have he : D.mean (ι n) g = (∑ i ∈ range m, D.mean (ι n) (f i)) / m := by
    simp only [mean,g,← mul_div_assoc,← sum_div,mul_sum]
    rw [sum_comm]
  have hv : D.mean (ι n) (D.smoothLoss q m) = D.relaxed q - D.mean (ι n) g := by
    rw [← mean_const hD (ι n) (D.relaxed q),mean_sub]
    rfl
  rw [hv,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,sub_div,← he,mul_div_cancel_left₀ _ h0,gap]
  ring

end Arm
end Competing
