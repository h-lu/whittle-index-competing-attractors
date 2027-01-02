module
public import Solutions.Noise.Separate

/-! The signed scalar walk before the first exit. The descending walk measures the unserved fraction against current capacity. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Function
open scoped Classical
namespace Competing

open Memory Memory.Node Colony Background
namespace Calendar.Island
variable {n d t s u a b j m : ℕ} {δ β η r : ℝ}

structure Sample where
  v : ℕ → ℝ
  c : ℕ → ℝ
  y : ℕ → ℝ
  z : ℕ → ℝ

variable {f g : Sample}

def crosses (f : Sample) (t : ℕ) := 13/20 * f.c t ≤ f.y t
def exit (n d a b : ℕ) (f : Sample) :=
  ∃ t, a ≤ t ∧ t < b ∧ t ≡ d [MOD period n] ∧ crosses f t

def string (n _d t : ℕ) (f : Sample) := ∀ u, Parent n t u → f.v u = 0

structure Law (n d a b : ℕ) (δ β η : ℝ) (f : Sample) : Prop where
  start : span n ≤ a
  delta : δ ∈ Set.Ioo (0:ℝ) (1/10000)
  beta : |β| ≤ δ/20
  error : η ≤ δ/100
  clear : ∀ u, u+blockLen n ≥ a → u < a → u ≡ d [MOD period n] → f.v u = 0
  width : ∀ t, a ≤ t → t < b → t ≡ d [MOD period n] → |f.c t-1| ≤ 1/100
  act : ∀ t, a ≤ t → t < b → t ≡ d [MOD period n] → f.v t = clip (f.c t) (f.y t)
  step : ∀ t, a ≤ t → t < b → t ≡ d [MOD period n] →
    |f.y t - ((1+2*δ)*mean n f.v t - δ + β + f.z t)| ≤ η

namespace Law
variable (h : Law n d a b δ β η f)
include h

theorem room (ht : a ≤ t) (hu : t < b) (hr : t ≡ d [MOD period n]) :
    99/100 ≤ f.c t ∧ f.c t ≤ 101/100 := by
  have ⟨hl,hv⟩ := abs_le.mp (h.width _ ht hu hr)
  constructor <;> linarith

theorem nonneg (ht : a ≤ t + blockLen n) (hu : t < b) (hr : t ≡ d [MOD period n]) :
    0 ≤ f.v t := by
  rcases lt_or_ge t a with hl|hl
  · rw [h.clear t ht hl hr]
  rw [h.act _ hl hu hr,clip]
  exact le_min (by linarith [(h.room hl hu hr).1]) (le_max_right ..)

theorem interior (ht : a ≤ t) (hu : t < b) (hr : t ≡ d [MOD period n])
    (hx : ¬crosses f t) :
    f.v t = max (f.y t) 0 ∧ f.v t < 7/10 := by
  have hc := h.room ht hu hr
  have he : f.y t < 13/20 * f.c t := lt_of_not_ge hx
  rw [h.act _ ht hu hr,clip,min_eq_right (max_le (by linarith) (by linarith))]
  exact ⟨rfl,max_lt (by linarith) (by norm_num)⟩

theorem first (ht : a ≤ t) (hu : t < b) (hr : t ≡ d [MOD period n])
    (hs : string n d t f) (hz : f.z t ≤ 3*δ/4) :
    f.v t = 0 ∧ ¬crosses f t := by
  have hh := mean_le (v := f.v) (h.start.trans ht) (x := 0) (fun _ hp => (hs _ hp).le)
  have he := (abs_le.mp (h.step _ ht hu hr)).2
  have hy : f.y t < 0 := by
    linarith [h.error,h.delta.1,(abs_le.mp h.beta).2,mul_nonpos_of_nonneg_of_nonpos h.delta.1.le hh]
  have hc := (h.room ht hu hr).1
  rw [h.act _ ht hu hr,clip,max_eq_right hy.le,min_eq_right (by linarith)]
  exact ⟨rfl,not_le.mpr (by linarith)⟩

theorem necessary (he : exit n d a b f) :
    ∃ t, a ≤ t ∧ t < b ∧ t ≡ d [MOD period n] ∧ 3*δ/4 < f.z t := by
  by_contra! hn
  have hi (t) (ht : a ≤ t) (hu : t < b) (hr : t ≡ d [MOD period n]) :
      f.v t = 0 ∧ ¬crosses f t := by
    induction t using Nat.strong_induction_on with
    | ind t ih =>
      refine h.first ht hu hr (fun u hp => ?_) (hn t ht hu hr)
      have := hp.lt
      rcases lt_or_ge u a with hl|hl
      · exact h.clear _ (ht.trans hp.near) hl (hp.same.trans hr)
      exact (ih _ hp.lt hl (by omega) (hp.same.trans hr)).1
  obtain ⟨t,ht,hu,hr,hx⟩ := he
  exact (hi t ht hu hr).2 hx

end Law

end Calendar.Island
end Competing
