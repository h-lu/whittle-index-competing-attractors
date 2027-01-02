module
public import Solutions.Calendar.Classify

/-! Slopes for the two C intervals, with the actual constants of the
paper. Even one blank residue suffices to verify the price slope sum. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset
open scoped Classical
namespace Competing.Calendar
variable {n : ℕ}

structure Schedule (n : ℕ) where
  δ : ℚ
  lam : ℚ
  level : Fin n → ℚ
  ext : Fin n → Bool

namespace Schedule
variable (S : Schedule n)

def α := (1+2*S.δ)/1000
def η := S.lam/1000000

def off (a : Bool) : Mode n → ℚ
  | .marker => 0
  | .opposite => 0
  | .direct j =>
    (if a then 5*S.level j else if S.ext j then 15*S.lam else 0) / 2000
  | .weak _ => S.η/2000
  | .other => 2/1000

def slope (a : Bool) (k : Step n) :=
  if k ∈ samples n then -S.α else S.off a (mode n (residue k))

structure Small : Prop where
  pos : 0 < S.δ
  small : S.δ < 1/10000
  width : 0 < S.lam
  thin : S.lam < 1
  levels : ∀ i, S.level i ∈ Set.Ioo (33/4 : ℚ) (35/4)

theorem sample (a : Bool) {k : Step n} (hk : k ∈ samples n) :
    S.slope a k = -S.α := ite_eq_left hk

theorem ordinary (a : Bool) {k : Step n} (hk : residue k ≠ 0) :
    S.slope a k = S.off a (mode n (residue k)) :=
  ite_eq_right fun he => hk (Nat.mod_eq_zero_of_dvd (sampled he))

theorem blank_rate {s} (h : mode n s = .other) {k : Step n}
    (hk : residue k = s) (a) : S.slope a k = 2/1000 := by
  have hs : residue k ≠ 0 := fun he => by rw [← hk,he,mode_marker] at h; contradiction
  rw [S.ordinary a hs,hk,h,off]

theorem opposite {k : Step n} (hk : residue k = half n) (a) : S.slope a k = 0 := by
  rw [S.ordinary a (hk.trans_ne (half_pos _).ne'),hk,mode_opposite,off]

variable {S}
namespace Small
variable (h : S.Small)
include h

theorem alpha : S.α ∈ Set.Ioo (0:ℚ) (1/500) := by
  unfold α;constructor <;> linarith [h.small,h.pos]

theorem off_range (a : Bool) (b) : S.off a b ∈ Set.Icc (0:ℚ) (1/4) := by
  cases b with
  | direct j =>
    rw [off]
    split_ifs <;> constructor <;> linarith [(h.levels j).1,(h.levels j).2,h.width,h.thin]
  | weak _ =>
    rw [off,η];constructor <;> linarith [h.width,h.thin]
  | _ => norm_num [off]

theorem other (a : Bool) {k : Step n} (hk : k ∉ samples n) : 0 ≤ S.slope a k := by
  rw [slope,ite_eq_right hk]
  exact (h.off_range a _).1

theorem bound (a : Bool) (k) : |S.slope a k| ≤ 1/4 := by
  rw [slope]
  split
  · rw [abs_neg,abs_of_pos h.alpha.1];linarith [h.alpha.2]
  rw [abs_of_nonneg (h.off_range a _).1]
  exact (h.off_range a _).2

theorem increase (a : Bool) : 0 < 1 + ∑ k, S.slope a k := by
  let r := pulse n
  have hr := (pulse_blank n).range
  have hl : r < period n := hr.2.trans (by unfold period;linarith [hr.1,hr.2])
  let B := univ.filter fun k : Step n => residue k = r
  have hc : B.card = 2000 := residue_count n r hl hr.1
  have hb (k) : (if k ∈ samples n then -S.α else 0) + (if k ∈ B then (2:ℚ)/1000 else 0) ≤
      S.slope a k := by
    by_cases he : k ∈ B
    · have hk : residue k = r := (mem_filter.mp he).2
      rw [S.blank_rate (pulse_blank n).mode_other hk a,ite_eq_left he]
      split <;> linarith [h.alpha.1]
    rw [ite_eq_right he,add_zero]
    split
    next hk => exact (S.sample a hk).ge
    next hk => exact h.other a hk
  have ht := sum_le_sum (s := univ) fun k _ => hb k
  rw [sum_add_distrib,sum_ite_mem,sum_ite_mem,univ_inter,univ_inter,
    sum_const,sum_const,sample_count,hc,nsmul_eq_mul,nsmul_eq_mul] at ht
  push_cast at ht
  linarith [h.alpha.2]

end Small
end Schedule
end Competing.Calendar
