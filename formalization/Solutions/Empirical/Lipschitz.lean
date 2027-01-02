module
public import Solutions.Empirical.Usage

/-! Propagation of the simultaneous controller-mass error through every active and passive cutoff. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Function
open scoped Classical
namespace Competing

open Memory Memory.Node Colony
open Background
namespace Empirical
variable {m p N K t u : ℕ} {P : Plan m p}

variable {b : Budget} {η : ℝ}

def factor (m : ℕ) := ((m:ℝ)+3)^2
def sizeError (m p : ℕ) := 1+((p:ℝ)+1)*factor m

theorem one (m p) : 1 ≤ sizeError m p := by
  unfold sizeError factor;exact le_add_of_nonneg_right (by positivity)

theorem sum_le {f : Ctrl m → ℝ} {s : Finset (Ctrl m)} (hη : 0 ≤ η)
    (hf : ∀ j, |f j| ≤ η) :
    |∑ j ∈ s, f j| ≤ ((m:ℝ)+3)*η := by
  have hh := (abs_sum_le_sum_abs _ _).trans (sum_le_sum (s := s) (fun j _ => hf j))
  rw [sum_const,nsmul_eq_mul] at hh
  refine hh.trans (mul_le_mul_of_nonneg_right ?_ hη)
  exact_mod_cast (show s.card ≤ m+3 by simpa [Ctrl] using card_le_univ s)

theorem parts_close {v w : Ctrl m → ℝ} (hv : ∀ j, |v j-w j| ≤ η)
    (y : ℝ) (j : Ctrl m) :
    |parts v y j - parts w y j| ≤ ((m:ℝ)+3)*η := by
  have hp := (abs_nonneg _).trans (hv j)
  have hh : η ≤ ((m:ℝ)+3)*η := le_mul_of_one_le_left hp (by linarith [Nat.cast_nonneg (α := ℝ) m])
  unfold parts
  split
  · refine (Calendar.lipschitz ..).trans (max_le ((hv _).trans hh) ?_)
    rw [sub_sub_sub_cancel_left,abs_sub_comm (tail w _),tail,tail,← sum_sub_distrib]
    exact sum_le hp hv
  refine (Calendar.lipschitz ..).trans (max_le ((hv _).trans hh) ?_)
  split
  · simp;positivity
  rw [sub_sub_sub_cancel_left,abs_sub_comm]
  exact (hv _).trans hh

theorem response_close {v w g : Ctrl m → ℝ} (hv : ∀ j, |v j-w j| ≤ η)
    (hg : ∀ j, |g j| ≤ 1) (y : ℝ) :
    |signalC v g (-y)+signalD v g y - (signalC w g (-y)+signalD w g y)| ≤ factor m*η := by
  have hp := (abs_nonneg _).trans (hv (c1 m))
  rw [← dot_parts,← dot_parts,← sum_sub_distrib,factor,sq,mul_assoc]
  refine sum_le (by positivity) fun j => ?_
  rw [← sub_mul,abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (hg _)).trans (parts_close hv _ _)

theorem day_close (h : P.Admissible) (hb : ∀ j k, |P.line j k| ≤ 1/4)
    (b : Budget) {x : Row m p b.N} (hp : precise P η x) (k : Age p) :
    |delivered P k x (take b.K x)/Background.mass P b.N -
      (P.device.φ k (clip 1 (-signal P b.K x)) + P.device.ψ k (signal P b.K x))| ≤ factor m*η := by
  rw [response b x h,h.legal.φ_clip,← reading,Hardware.responseAt]
  refine response_close (width b x h hp) (fun j => ?_) _
  rw [Hardware.g,h.line_eq,← Rat.cast_abs]
  exact_mod_cast (show |P.line j k| ≤ 1 by linarith [hb j k])

end Empirical
end Competing
