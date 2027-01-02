module
public import Solutions.Excursion.Growth

/-! Oscillation through a common grid point. Each start can use a
different time to reach the same point. No mixing-time estimate is assumed. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter Topology Finset Real
open scoped Classical
namespace Competing
variable {X : Type*} [Fintype X] {Q : FinChain X} {S : X → Prop}
  {y : X} {e p K M : ℝ} {f : X → ℝ}

namespace FinChain

theorem absorbing.majorize (h : Q.absorbing S) (hS : ∀ i, S i → f i ≤ M)
    (hf : ∀ i, ¬ S i → f i ≤ K + Q.T f i) (i : X) :
    f i ≤ M + K * Q.duration S i := by
  have hv : ∀ j, ¬ S j → (f - fun _ : X => M) j ≤ K + Q.T (f - fun _ : X => M) j := by
    intro j hj
    rw [map_sub,Q.const,Pi.sub_apply,Pi.sub_apply]
    linarith [hf _ hj]
  have ht := h.subsolution (g := f - fun _ : X => M) (fun j hj => sub_nonpos.mpr (hS _ hj)) hv i
  rw [Pi.sub_apply] at ht
  linarith

variable [DecidableEq X]

theorem difference (hy : S y) (hp : 0 ≤ p) (hm : 0 ≤ M)
    (hb : ∀ i j, f i - f j ≤ M)
    (h : ∀ i, S i → ∃ n, Q.inside n i S e ∧ p ≤ (Q.mat^n) i y ∧ f i - (Q.T^n) f i ≤ K)
    {x} (hx : S x) : p * (f x - f y) ≤ K + M*e := by
  obtain ⟨u,hu,hh⟩ := exists_max_image (univ.filter S) f ⟨y,mem_filter.mpr ⟨mem_univ _,hy⟩⟩
  have hr (j) (hj : S j) : f j ≤ f u := hh j (mem_filter.mpr ⟨mem_univ _,hj⟩)
  obtain ⟨n,h1,h2,h3⟩ := h u (mem_filter.mp hu).2
  have ht := h1.drop hy hm hr (fun i => sub_le_iff_le_add'.mp (hb i u))
  linarith [mul_le_mul_of_nonneg_right h2 (sub_nonneg.mpr (hr y hy)),
    mul_le_mul_of_nonneg_left (hr x hx) hp]

theorem oscillation (hy : S y) (hp : 0 ≤ p) (hm : 0 ≤ M)
    (hb : ∀ i j, f i - f j ≤ M)
    (h : ∀ i, S i → ∃ n, Q.inside n i S e ∧ p ≤ (Q.mat^n) i y ∧ |f i - (Q.T^n) f i| ≤ K)
    {x z} (hx : S x) (hz : S z) : p * (f x - f z) ≤ 2*(K + M*e) := by
  have h1 := difference (Q := Q) (K := K) (e := e) hy hp hm hb (by
    intro i hi
    obtain ⟨n,h1,h2,h3⟩ := h i hi
    exact ⟨_,h1,h2,(abs_le.mp h3).2⟩) hx
  have h2 := difference (Q := Q) (K := K) (e := e) (f := -f) hy hp hm (by
    intro i j; simp only [Pi.neg_apply]; linarith [hb j i]) (by
    intro i hi
    obtain ⟨n,h1,h2,h3⟩ := h i hi
    exact ⟨n,h1,h2,by rw [map_neg,Pi.neg_apply,Pi.neg_apply]; linarith [abs_le.mp h3]⟩) hz
  simp only [Pi.neg_apply] at h2
  linarith

end FinChain

theorem Budget.cancel_decay (b : Budget) (a : ℝ) : b.decay (-a) * b.decay a = 1 := by
  rw [← b.decay_add,neg_add_cancel,b.decay_zero]

theorem budgets.small_product (S : Set ℝ) {c e ε : ℝ}
    (hc : 0 < c) (he : 0 < e) (hε : 0 < ε) (k u : ℝ) (hk : 0 ≤ k) (hu : 0 ≤ u) :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ b in budgets S, ∀ T : ℝ, b.decay (-c) ≤ T →
      2*(k+u*T*b.decay e) ≤ b.decay a * (ε*T) := by
  let v := min c e
  have hv : 0 < v := lt_min hc he
  have ht := (decay S (half_pos hv)).const_mul (2*(k+u))
  rw [mul_zero] at ht
  refine ⟨_,half_pos hv,?_⟩
  filter_upwards [ht.eventually (gt_mem_nhds hε)] with b hb
  intro T hT
  have hT' := (b.decay_pos _).trans_le hT
  have h1 : 1 ≤ T*b.decay v := (b.cancel_decay c).symm.trans_le
    (mul_le_mul hT (b.decay_anti.antitone (min_le_left ..)) (b.decay_pos _).le hT'.le)
  have h2 : b.decay e ≤ b.decay v := b.decay_anti.antitone (min_le_right ..)
  have h3 : b.decay (v/2) * b.decay (v/2) = b.decay v := by rw [← b.decay_add,add_halves]
  have h4 := mul_le_mul_of_nonneg_right hb.le (mul_nonneg (b.decay_pos (v/2)).le hT'.le)
  linarith [mul_le_mul_of_nonneg_left h1 hk,
    mul_le_mul_of_nonneg_left h2 (mul_nonneg hu hT'.le),congrArg (2*(k+u)*T*·) h3]

end Competing
