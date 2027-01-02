module
public import Solutions.Island.Force

/-! Before the threshold, one zero under small noise bounds all its parents. The negative drift then clears a full memory. -/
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
def pause (n d s b : ℕ) (f : Sample) :=
  ∃ t, s+blockLen n ≤ t ∧ t ≤ b ∧
    ∀ u, t ≤ u+blockLen n → u < t → u ≡ d [MOD period n] → f.v u = 0

namespace Law
variable (h : Law n d a b δ β η f)
include h

theorem below (ht : a ≤ t) (hu : t < b) (hd : t ≡ d [MOD period n])
    (hv : f.v t = 0) (hz : -(δ/10) ≤ f.z t) :
    ∀ u, Parent n t u → f.v u ≤ 1/5 := by
  have hc := (h.room ht hu hd).1
  have hy : f.y t ≤ 0 := by
    by_contra! hh
    have : 0 < f.v t := by
      rw [h.act t ht hu hd,clip]
      exact lt_min (by linarith) (hh.trans_le (le_max_left ..))
    exact this.ne' hv
  have hp (u) (hh : Parent n t u) :=
    h.nonneg (ht.trans hh.near) (hh.lt.trans hu) (hh.same.trans hd)
  have hm := le_mean (h.start.trans ht) hp
  have hh : mean n f.v t ≤ 2*δ := by
    linarith [h.delta.1,h.error,(abs_le.mp h.beta).1,(abs_le.mp (h.step t ht hu hd)).1,
      mul_nonneg h.delta.1.le hm]
  intro u huh
  obtain ⟨k,hk,rfl⟩ := parent_step huh
  have hi := single_le_sum (f := fun k => f.v (back t k))
    (fun k hk => hp _ (back_parent (h.start.trans ht) hk)) hk
  unfold mean at hh
  linarith [h.delta.2]

theorem falls (ht : a ≤ t) (hu : t < b) (hd : t ≡ d [MOD period n])
    (hz : f.z t ≤ δ/10) (hm : mean n f.v t ≤ 1/5) (hp : 0 < f.v t) :
    f.v t + δ/4 ≤ mean n f.v t := by
  have hv : f.v t ≤ max (f.y t) 0 := by rw [h.act _ ht hu hd];exact min_le_right ..
  have hy : 0 < f.y t := by simpa using hp.trans_le hv
  rw [max_eq_left hy.le] at hv
  linarith [(abs_le.mp (h.step t ht hu hd)).2,h.error,h.delta.1,
    (abs_le.mp h.beta).2,mul_le_mul_of_nonneg_left hm h.delta.1.le]

theorem wash (hs : a ≤ s) (ht : s ≤ t) (hu : t+duration n (δ/4) ≤ j)
    (hb : j ≤ b) (hd : t ≡ d [MOD period n]) (hv : f.v t = 0)
    (hz : ∀ u, t ≤ u → u < j → u ≡ d [MOD period n] → |f.z u| ≤ δ/10) :
    pause n d s j f := by
  have h₁ := hs.trans ht
  have hl := block_pos n
  rw [duration,add_mul,one_mul,← add_assoc] at hu
  have h₂ : t < j := by omega
  have hp := h.below h₁ (h₂.trans_le hb) hd hv (abs_le.mp (hz t le_rfl h₂ hd)).1
  have hi (u) (ht' : t ≤ u) (hu' : u < j) (hd' : u ≡ d [MOD period n]) :
      mean n f.v u ≤ 1/5 ∧ f.v u ≤ 1/5 := by
    induction u using Nat.strong_induction_on with
    | ind u ih =>
      have hm : mean n f.v u ≤ 1/5 := by
        refine mean_le (h.start.trans (h₁.trans ht')) fun v hv => ?_
        have he := hv.same.trans hd'
        rcases lt_or_ge v t with hf|hf
        · exact hp v ⟨hf,ht'.trans hv.near,he.trans hd.symm⟩
        exact (ih _ hv.lt hf (hv.lt.trans hu') he).2
      refine ⟨hm,?_⟩
      rcases le_or_gt (f.v u) 0 with hh|hh
      · linarith
      linarith [h.delta.1,h.falls (h₁.trans ht') (hu'.trans_le hb) hd'
        (abs_le.mp (hz u ht' hu' hd')).2 hm hh]
  refine ⟨j,by omega,le_rfl,fun u hu' hv' hd' => ?_⟩
  have ht' : t ≤ u := by omega
  have hh := h₁.trans ht'
  apply le_antisymm _ (h.nonneg (by omega) (by omega) hd')
  let v := fun k => if k ≡ d [MOD period n] then f.v k else 0
  suffices v u ≤ 0 by simpa [v,hd'] using this
  refine extinct (n := n) (a := t) (v := v) (by linarith [h.delta.1])
    (enough (r := δ/4) (by linarith [h.delta.1])) (by omega) ?_ ?_
  · intro k hk hk'
    unfold v;split
    next hr => linarith [(hi k hk (by omega) hr).2]
    exact zero_le_one
  intro k hk hk' hr hx
  have he := hr.trans hd'
  simp only [v,ite_eq_left he] at hx
  obtain ⟨l,hl,hv⟩ := mean_max (h.start.trans (h₁.trans hk)) f.v
  refine ⟨l,hl,?_⟩
  rw [show v k = f.v k from ite_eq_left he,show v l = f.v l from ite_eq_left (hl.same.trans he)]
  exact (h.falls (h₁.trans hk) (by omega) he (abs_le.mp (hz k hk (by omega) he)).2
    (hi _ hk (by omega) he).1 hx).trans hv

end Law

end Calendar.Island
end Competing
