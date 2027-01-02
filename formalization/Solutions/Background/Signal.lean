module
public import Solutions.Background.Read

/-! Unclipped reading on the grid. The date-t noise is the centered
sum of the N reservoir coins in column t−1, divided by Nε. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Function
open scoped Classical
namespace Competing

open Memory Memory.Node Colony
namespace Background
variable {m p N K t u : ℕ} {P : Plan m p}

variable {s T : ℕ} {η : ℝ} {z : Film m p N}
  {π : Colony.Rule m p N} {x : Row m p N}

def signal (P : Plan m p) (K : ℕ) (x : Row m p N) :=
  ((high x).card-(K:ℝ))/mass P N

def Z (P : Plan m p) (z : Film m p N) (t : ℕ) := coins (z (t-1))/mass P N
def echo (P : Plan m p) (π : Colony.Rule m p N) (X : Path m p N) (t : ℕ) :=
  ∑ k : Age p, delivered P k (X (t-(k.val+1))) (π (t-(k.val+1)) (X (t-(k.val+1)))) / mass P N

theorem Good.at_date (h : Good P η T z) (ht : p+2 ≤ t) (hu : t ≤ T)
    (π : Colony.Rule m p N) (x : Row m p N) : precise P η (showAt P π x z t) := by
  let s := t-(p+2)
  have he : s+(p+2) = t := by unfold s;omega
  have hh := (h s (he.trans_le hu)).1
  rw [show t = s+p+1+1 by omega,Colony.succ]
  exact hh.precise _ _

theorem ready.sim (h : ready P η (Chance.shift s z)) (hp : Regular π) (x : Row m p N) :
    let X := showAt P π x z
    |((high (X (s+(p+2)))).card:ℝ) -
      (∑ k : Age p, delivered P k (X (s+time k)) (π (s+time k) (X (s+time k)))) -
      coins (z (s+(p+1))) - N*(P.device.station readTest:ℝ)| ≤ η*mass P N := by
  let X := showAt P π x z
  obtain ⟨w,hw⟩ := listing hp X s
  have he (i) := realize (on_film P π x z s i) (rule w i)
    (fun j hj l hl => hw _ hj i l hl)
  have hs := h w
  simp only [he,sum_sub_distrib,high_total,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,
    center] at hs
  dsimp only [delivered,coins]
  rw [sum_comm]
  simp only [transpose,Chance.shift] at hs
  apply le_trans _ hs
  exact le_of_eq (by congr 1;ring)

theorem Good.reading (h : Good P η T z) (ht : p+2 ≤ t) (hu : t ≤ T)
    (ha : P.Admissible) (hn : 0 < N) (hp : Regular π) (x : Row m p N) (K) :
    let X := showAt P π x z
    |signal P K (X t) - ((P.device.offset P.excess:ℝ) - P.device.β ((K:ℝ)/N)
      + echo P π X t + Z P z t)| ≤ η := by
  have hm := mass_pos ha hn
  let s := t-(p+2)
  have he : s+(p+2) = t := by unfold s;omega
  have hl (k : Age p) : s+time k = t-(k.val+1) := by unfold time;have := k.isLt;omega
  have hv := (h s (he.trans_le hu)).2.sim hp x
  dsimp only at hv
  simp only [he,hl,show s+(p+1) = t-1 by omega,ha.legal.center ha.balanced] at hv
  dsimp only [signal,echo,Z,Hardware.β]
  rw [← abs_of_pos hm] at hv
  rw [← mul_le_mul_iff_left₀ hm,← abs_of_pos hm,← abs_mul]
  rw [← sum_div]
  refine le_trans (le_of_eq ?_) hv
  rw [abs_of_pos hm]
  congr 1
  push_cast
  have he' : (P.device.ε:ℝ) = P.ε := rfl
  simp only [he',mass]
  have := Rat.cast_pos (K := ℝ) |>.mpr ha.eps
  have : 0 < (N:ℝ) := Nat.cast_pos.mpr hn
  field_simp;ring

end Background
end Competing
