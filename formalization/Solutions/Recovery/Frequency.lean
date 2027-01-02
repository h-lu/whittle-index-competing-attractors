module
public import Solutions.Recovery.Deficit

/-! Prefix rationing attains at least the smaller of the allowance and
the unrestricted selector's frequency. At small allowances it saturates
the constraint. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Filter Topology
open scoped Classical
namespace Competing
open Support
variable {d : ℕ} {D : Arm d} {b : Budget} {C : Construction d} {ι : Initial d b}
  {f : Pop d b → Move b} {δ α : ℝ} {g : Pop d b → ℝ}

namespace ration

theorem cost (hD : D.Stochastic) (hδ : 0 ≤ δ) (ha : α ∈ Set.Icc (0:ℝ) 1)
    (ha' : α ≤ δ) (hf : ∀ x, α + g x ≤ changed x (f x) + ∑ y, D.step x (f x) y * g y)
    (ι : Initial d b) (ε : ℝ) (he : 0 < ε) {n : ℕ} (hn : 0 < n) :
    α - ε - (width g + width g ^ 2 / ε) / n ≤ D.frequencyAverage (ration δ f) ι n := by
  let v := (n:ℝ)*α - width g
  have hn' : 0 < (n:ℝ) := by positivity
  let σ := ration δ f
  have hh :
      D.expect σ ι n (fun p _ => (v - dates p) * (ε*n)) ≤
        D.expect σ ι n (fun p x => penalty g α p x + (ε*n)^2) := by
    apply Arm.expect_on hD
    intro p _ hl x
    have h : v - dates p ≤ max (deficit g α p x) 0 := by
      refine le_trans ?_ (le_max_left ..)
      rw [deficit,hl]
      unfold v width
      linarith [(bound g x).2]
    refine (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ ε*n)).trans ?_
    unfold penalty
    nlinarith [sq_nonneg (max (deficit g α p x) 0 - ε*n)]
  rw [Arm.expect_mul,Arm.expect_sub,Arm.expect_const hD,Arm.expect_add,Arm.expect_const hD] at hh
  have hu := hh.trans (add_le_add (cumulative hD hδ ha ha' hf ι n) le_rfl)
  rw [Arm.frequency_dates hD,le_div_iff₀ hn']
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < ε*n by positivity)
  change (_ - _ / (n:ℝ)) * _ * _ ≤ D.expect σ ι n (fun p _ => (dates p:ℝ)) * _
  rw [sub_mul,div_mul_cancel₀ _ hn'.ne',← mul_assoc,sub_mul,add_mul,div_mul_cancel₀ _ he.ne']
  unfold v at hu
  linarith

theorem lower (hD : D.Stochastic) (hp : D.positive) (hδ : 0 ≤ δ)
    (f : Pop d b → Move b) (ι : Initial d b) :
    min δ (D.frequency (deterministic f) ι) ≤ D.frequency (ration δ f) ι := by
  let a := min δ (D.frequency (deterministic f) ι)
  have hr := Arm.frequency_range hD (deterministic f) ι
  have ha : a ∈ Set.Icc (0:ℝ) 1 := ⟨le_min hδ hr.1,(min_le_right ..).trans hr.2⟩
  obtain ⟨g,hg⟩ := Arm.frequency_poisson hD hp f ι
  have hf (x) : a + g x ≤ changed x (f x) + ∑ y, D.step x (f x) y * g y :=
    (add_le_add (min_le_right ..) le_rfl).trans_eq (hg x)
  apply le_of_forall_pos_le_add
  intro ε he
  apply sub_le_iff_le_add.mp
  have ht : Tendsto (fun n : ℕ => a - ε - (width g + width g ^ 2 / ε) / n) atTop
      (𝓝 (a-ε)) := by
    simpa only [sub_zero] using
      (tendsto_natCast_atTop_atTop.const_div_atTop (width g + width g ^ 2 / ε)).const_sub (a-ε)
  have hu := (Arm.average_bounded hD (ration δ f) ι changed).1
  rw [← Arm.frequency_eq] at hu
  exact ht.limsup_eq.symm.trans_le
    (limsup_le_limsup ((eventually_gt_atTop 0).mono (fun _ hn =>
      cost hD hδ ha (min_le_left ..) hf ι ε he hn)) ht.isBoundedUnder_ge.isCoboundedUnder_le hu)

end ration
end Competing
