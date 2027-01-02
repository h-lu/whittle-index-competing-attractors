module
public import Solutions.Island.Drift

/-! Ascent under a prescribed sequence, and separation of two opposite continuations of any single history. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Function
open scoped Classical
namespace Competing

open Memory Memory.Node Colony Background
namespace Calendar.Island
variable {n d t s u a b j m : ℕ} {δ β η r : ℝ}

variable {f g : Sample}
namespace Law
variable (h : Law n d a b δ β η f)
include h

theorem force (hb : a+duration n δ ≤ b)
    (hz : ∀ t, a ≤ t → t < a+duration n δ → t ≡ d [MOD period n] → 3*δ ≤ f.z t) :
    exit n d a b f := by
  by_contra hn
  have hc (t) (ht : a ≤ t) (hu : t < a+duration n δ) (hr : t ≡ d [MOD period n]) :=
    h.interior ht (hu.trans_le hb) hr (fun hx => hn ⟨t,ht,hu.trans_le hb,hr,hx⟩)
  obtain ⟨t,h₁,h₂,h₃,h₄⟩ := grows (d := d) f.v h.start h.delta.1 le_rfl
    (fun u hu hv hr => (h.clear u hu hv hr).ge) (fun t ht hu hr hm => by
      rw [(hc _ ht hu hr).1]
      apply le_trans _ (le_max_left ..)
      linarith [(abs_le.mp (h.step _ ht (hu.trans_le hb) hr)).1,h.error,h.delta.1,
        (abs_le.mp h.beta).1,hz _ ht hu hr,mul_nonneg h.delta.1.le hm])
  linarith [(hc _ h₁ h₂ h₃).2]

theorem split (hg : Law n d a b δ β η g)
    (hs : a ≤ s) (hb : s+duration n r ≤ b) (hr : 0 < r) (he : η ≤ r/2)
    (ho : ∀ u, s ≤ u + blockLen n → u < s → u ≡ d [MOD period n] → f.v u = g.v u)
    (hf : ∀ t, s ≤ t → t < s+duration n r → t ≡ d [MOD period n] →
      ¬crosses f t ∧ r ≤ f.z t)
    (hl : ∀ t, s ≤ t → t < s+duration n r → t ≡ d [MOD period n] →
      ¬crosses g t ∧ g.z t ≤ -r) :
    ∃ t, s ≤ t ∧ t < s+duration n r ∧ t ≡ d [MOD period n] ∧ g.v t = 0 := by
  by_contra! hn
  obtain ⟨t,h₁,h₂,h₃,h₄⟩ := grows (d := d) (fun t => f.v t-g.v t) (h.start.trans hs)
    hr le_rfl (fun u hu hv h' => sub_nonneg.mpr (ho u hu hv h').ge) (fun t ht hu h' hm => by
      have hi := hs.trans ht
      have hj := hu.trans_le hb
      have hv := hn t ht hu h'
      have hf' := hf _ ht hu h'
      have hl' := hl _ ht hu h'
      have hh := (hg.interior hi hj h' hl'.1).1
      have hy : 0 < g.y t := by
        by_contra! hy
        exact hv (hh.trans (max_eq_right hy))
      rw [hh,max_eq_left hy.le,(h.interior hi hj h' hf'.1).1]
      have hm' : mean n (fun t => f.v t - g.v t) t = mean n f.v t - mean n g.v t := by
        simp only [mean,sum_sub_distrib,sub_div]
      rw [hm'] at hm ⊢
      linarith [(abs_le.mp (h.step _ hi hj h')).1,(abs_le.mp (hg.step _ hi hj h')).2,
        hf'.2,hl'.2,mul_nonneg h.delta.1.le hm,le_max_left (f.y t) 0])
  have hu := h₂.trans_le hb
  linarith [(h.interior (hs.trans h₁) hu h₃ (hf _ h₁ h₂ h₃).1).2,
    hg.nonneg ((hs.trans h₁).trans (Nat.le_add_right ..)) hu h₃]

end Law

end Calendar.Island
end Competing
