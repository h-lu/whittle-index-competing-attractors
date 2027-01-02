module
public import Solutions.Component.High

/-! Subtract two consecutive moving averages. At a global extremum
the new value and the deleted sample must both equal that extremum.
Propagation through one full window identifies its level. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Competing.Memory Function
namespace Competing.Calendar
variable {n t s r j : ℕ} {P : Layout n} {w δ ε : ℚ} {θ : Trim n} {v : Values n} {q : ℝ}

theorem mean_slide (v : ℕ → ℝ) (n t : ℕ) :
    1000 * (mean n v (t+period n) - mean n v t) = v t - v (t-blockLen n) := by
  let f (i : ℕ) := v (t-i*period n)
  have h₁ (i : Fin 1000) : v (back (t+period n) (lagAt n i)) = f i.val := by
    rw [back,lagAt_ticks,Nat.succ_mul,Nat.add_sub_add_right]
  have h₂ (i : Fin 1000) : v (back t (lagAt n i)) = f (i.val+1) := by
    rw [back,lagAt_ticks]
  rw [mean,mean,samples,sum_image (lagAt_inj n).injOn,sum_image (lagAt_inj n).injOn]
  simp only [h₁,h₂]
  rw [Fin.sum_univ_eq_sum_range f,Fin.sum_univ_eq_sum_range (fun i => f (i+1))]
  have hh := (sum_range_succ f 1000).symm.trans (sum_range_succ' f 1000)
  rw [show f 0 = v t by simp [f],show f 1000 = v (t-blockLen n) from rfl] at hh
  linarith only [hh]

theorem block_phase (n t) : t+blockLen n ≡ t [MOD period n] := by
  rw [blockLen,mul_comm];exact plusPeriods ..

theorem block_back (ht : span n ≤ t) : t-blockLen n ≡ t [MOD period n] := by
  have h := block_phase n (t-blockLen n)
  rw [Nat.sub_add_cancel (by rw [twice] at ht;omega)] at h
  exact h.symm

theorem immediate_back (ht : s < t) (he : t ≡ s [MOD period n]) :
    ∃ u ≥ s, t = u + period n ∧ u ≡ s [MOD period n] := by
  obtain ⟨k,hk⟩ := (Nat.modEq_iff_dvd' ht.le).mp he.symm
  cases k with
  | zero => rw [mul_zero] at hk;omega
  | succ k =>
    rw [Nat.mul_succ] at hk
    exact ⟨_,Nat.le_add_right _ (period n*k),by omega,plusPeriods ..⟩

theorem mean_flat {v : ℕ → ℝ} {M} (ht : span n ≤ t)
    (h : ∀ u, Parent n t u → v u = M) : mean n v t = M :=
  le_antisymm (mean_le ht fun _ hu => (h _ hu).le) (le_mean ht fun _ hu => (h _ hu).ge)

theorem extreme_level {v : ℕ → ℝ} {δ A : ℝ} (ht : span n ≤ t) (hd : 0 < δ)
    (he : ∀ s ≥ t, s ≡ t [MOD period n] → v s = (1+2*δ)*mean n v s - A)
    (hm : (∀ s, s ≡ t [MOD period n] → v s ≤ v t) ∨
      (∀ s, s ≡ t [MOD period n] → v t ≤ v s)) :
    v t = A / (2*δ) := by
  have hc (s) (hs : t ≤ s) (hs' : s ≡ t [MOD period n]) : v s = v t := by
    induction s using Nat.strong_induction_on with
    | ind s ih =>
      rcases hs.eq_or_lt with h|h
      · exact congrArg v h.symm
      obtain ⟨r,hr,rfl,hr'⟩ := immediate_back h hs'
      have h₀ := ih r (Nat.lt_add_of_pos_right (length_pos n)) hr hr'
      have h₁ := he r hr hr'
      have h₂ := he _ hs hs'
      have h₃ := mean_slide v n r
      have h₄ : 1000*(v (r+period n)-v t) = (1+2*δ)*(v t-v (r-blockLen n)) := by
        rw [← h₀,h₂,h₁]
        linarith only [congrArg (fun z => (1+2*δ)*z) h₃,h₁,
          congrArg (fun z => (1+2*δ)*z) h₁]
      have hb := (block_back (ht.trans hr)).trans hr'
      rcases hm with hm|hm
      · exact le_antisymm (hm _ hs') (by
          linarith only [h₄,mul_nonneg (by linarith : 0 ≤ 1+2*δ) (sub_nonneg.mpr (hm _ hb))])
      exact le_antisymm (by
        linarith only [h₄,mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ 1+2*δ)
          (sub_nonpos.mpr (hm _ hb))]) (hm _ hs')
  have h := he _ (Nat.le_add_right ..) (block_phase n t)
  have hf : mean n v (t+blockLen n) = v t := by
    refine mean_flat (by omega) fun s hs => hc s ?_ (hs.same.trans (block_phase n t))
    have := hs.near;omega
  rw [hf,hc _ (Nat.le_add_right ..) (block_phase n t)] at h
  exact (eq_div_iff (by positivity)).mpr (by linarith only [h])

end Competing.Calendar
