module
public import Solutions.Empirical.Lipschitz

/-! A finite noisy delay equation for the exact Whittle path, with additive reservoir noise and an explicit uniform remainder. -/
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

variable {T : ℕ} {b : Budget} {x : Row m p b.N} {z : Film m p b.N}

def actual (P : Plan m p) (b : Budget) (x : Row m p b.N) (z : Film m p b.N) :=
  showAt P (active b.K) x z
def y (P : Plan m p) (b : Budget) (x : Row m p b.N) (z : Film m p b.N) :=
  signal P b.K ∘ actual P b x z
def v (P : Plan m p) (b : Budget) (x : Row m p b.N) (z : Film m p b.N) :=
  fun t => clip 1 (-y P b x z t)

theorem level (t) : v P b x z t ∈ Set.Icc (0:ℝ) 1 := Calendar.read_le _

theorem echo_bound (h : P.Admissible) (hb : ∀ j k, |P.line j k| ≤ 1/4)
    (hz : Good P η T z) (ht : 2*p+3 ≤ t) (hu : t ≤ T) :
    |echo P (active b.K) (actual P b x z) t - P.device.delayed (v P b x z) (y P b x z) t| ≤
      ((p:ℝ)+1)*factor m*η := by
  rw [echo,Hardware.delayed,← sum_sub_distrib]
  have hh (k : Age p) (_ : k ∈ univ) := day_close h hb b
    (hz.at_date (t := t-(k.val+1)) (by have := k.isLt;omega) (by omega) (active b.K) x) k
  refine (abs_sum_le_sum_abs _ _).trans (le_trans (sum_le_sum hh) ?_)
  rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,← mul_assoc];push_cast;exact le_rfl

theorem delay (h : P.Admissible) (hb : ∀ j k, |P.line j k| ≤ 1/4)
    (hz : Good P η T z) (ht : 2*p+3 ≤ t) (hu : t ≤ T) :
    |y P b x z t - ((P.device.offset P.excess:ℝ) - P.device.β b.alpha
        + P.device.delayed (v P b x z) (y P b x z) t) - Z P z t| ≤ sizeError m p*η := by
  have hh : |y P b x z t - ((P.device.offset P.excess:ℝ) - P.device.β b.alpha
        + echo P (active b.K) (actual P b x z) t + Z P z t)| ≤ η :=
    hz.reading (by omega) hu h (b.pos.trans b.lt) (active_regular b.K) x b.K
  have he := echo_bound (b := b) (x := x) h hb hz ht hu
  rw [sizeError,abs_le]
  constructor <;> linarith [(abs_le.mp hh).1,(abs_le.mp hh).2,(abs_le.mp he).1,(abs_le.mp he).2]

theorem zero (h : P.Admissible) (hv : v P b x z t = 0) :
    ∀ i, lane (actual P b x z t i) → take b.K (actual P b x z t) i = false := by
  let X := actual P b x z t
  have hg : (b.K:ℝ) ≤ (high X).card := by
    by_contra! he
    have hc : 0 < -y P b x z t :=
      neg_pos.mpr (div_neg_of_neg_of_pos (sub_neg.mpr he) (mass_pos h (b.pos.trans b.lt)))
    have : 0 < v P b x z t := lt_min zero_lt_one (hc.trans_le (le_max_left ..))
    exact this.ne' hv
  have hl : b.K ≤ (high X).card := by exact_mod_cast hg
  intro i hi
  rw [take,first_place _ hi,decide_eq_false_iff_not]
  exact not_lt.mpr (hl.trans (Nat.le_add_right ..))

end Empirical
end Competing
