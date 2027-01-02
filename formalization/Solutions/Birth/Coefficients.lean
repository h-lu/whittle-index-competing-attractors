module
public import Solutions.Birth.Plan

/-! Numerical conditions on a routed table of slopes. The transition
laws are computed from this table, with a separate reset probability.
The sampling schedule is a finite set of ages (lag minus one). -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset
open scoped Classical
namespace Competing.Memory
variable {m p : ℕ}

structure Table (m p : ℕ) where
  δ : ℚ
  width : Ctrl m → ℚ
  line : Ctrl m → Birth.Field p
  samples : Finset (Age p)
  input : Ctrl m → Bool

namespace Table
open Birth
variable (S : Table m p)

def α := (1+2*S.δ)/1000

def excess (ε : ℚ) (k : Age p) :=
  if k ∈ S.samples then S.α / (2*(1-64*ε)^(k.val+1)) else 0

def make (ε : ℚ) (t : Ctrl m → Tilt p) : Plan m p where
  ε := ε
  width := S.width
  line := S.line
  excess := S.excess ε
  tune i := if S.input i then some (t i) else none

structure Fits : Prop where
  pos : 0 < S.δ
  small : S.δ < 1/10000
  widths : ∀ i, 0 < S.width i
  total : ∑ i, S.width i = 13
  one : S.width (c1 m) = 1/5
  two : S.width (c2 m) = 4/5
  wide : 8 ≤ S.width (d0 m)
  neutral : ∀ k, S.line (d0 m) k = 0
  count : S.samples.card = 1000
  bound : ∀ i k, |S.line i k| ≤ 1/4
  zero : ∀ i, ref i = true → ∑ k, S.line i k = 0
  sign : ∀ i, ref i = false → 0 < 1 + ∑ k, S.line i k
  sample : ∀ i, ref i = false → ∀ k ∈ S.samples, S.line i k = -S.α
  other : ∀ i, ref i = false → ∀ k ∉ S.samples, 0 ≤ S.line i k
  input_size : ∀ i, S.input i = true → (∑ k, 2*|S.line i k| / (99/100)) < 1/2

def perturb (t : Ctrl m → Tilt p) :=
  ∀ i, S.input i = true → ∀ k, t i k k = 0 ∧ normRow (t i) k ≤ |S.line i k|

structure Slow (p : ℕ) (ε : ℚ) : Prop where
  pos : 0 < ε
  survive : 0 < 1-64*ε
  retain : 99/100 < (1-64*ε)^(p+2)

variable {S} {ε : ℚ} {t : Ctrl m → Tilt p}

theorem Slow.lag (h : Slow p ε) (k : Age p) :
    (1-64*ε)^(k.val+1) ∈ Set.Icc (99/100 : ℚ) 1 := by
  have hu : 1-64*ε ≤ 1 := by linarith [h.pos]
  exact ⟨h.retain.le.trans (pow_le_pow_of_le_one h.survive.le hu (by have := k.isLt;omega)),
    pow_le_one₀ h.survive.le hu⟩

theorem Slow.exists_small (p : ℕ) (c : ℚ) (hc : 0 < c) :
    ∃ ε < c, Slow p ε := by
  obtain ⟨ε,hε,he⟩ := exists_between (lt_min hc (by positivity : (0:ℚ) < 1/(6400*(p+2:ℚ))))
  have hl := (lt_div_iff₀ (by positivity : (0:ℚ) < 6400*(p+2:ℚ))).mp (lt_min_iff.mp he).2
  have hr : 0 < 1-64*ε := by nlinarith [mul_nonneg hε.le (Nat.cast_nonneg (α := ℚ) p)]
  refine ⟨ε,(lt_min_iff.mp he).1,hε,hr,?_⟩
  have hh := one_add_mul_le_pow (show -2 ≤ -(64*ε) by linarith) (p+2)
  rw [← sub_eq_add_neg] at hh
  push_cast at hh
  linarith

theorem Fits.move_bound (h : S.Fits) (he : Slow p ε) (t) (i k) :
    |(S.make ε t).move i k| ≤ 1/3 := by
  change |S.line i k / (1-64*ε)^(k.val+1)| ≤ _
  rw [abs_div,abs_of_pos (pow_pos he.survive _),div_le_iff₀ (pow_pos he.survive _)]
  linarith [(he.lag k).1,h.bound i k]

theorem Fits.alpha (h : S.Fits) : S.α ∈ Set.Ioo (0:ℚ) (1/500) := by
  unfold α
  constructor <;> linarith [h.small,h.pos]

theorem Fits.extra (h : S.Fits) (he : Slow p ε) (k : Age p) :
    S.excess ε k ∈ Set.Icc (0:ℚ) (1/10) := by
  rw [excess]; split
  · have hu := pow_pos he.survive (k.val+1)
    exact ⟨div_nonneg h.alpha.1.le (by positivity),
      (div_le_iff₀ (by positivity)).mpr (by linarith [h.alpha.2,(he.lag k).1])⟩
  norm_num

theorem Fits.tilt (h : S.Fits) (he : Slow p ε) (ht : S.perturb t) {i}
    (hi : S.input i = true) : Birth.Budget ((S.make ε t).move i) (t i) := by
  have hh (k) : rate ((S.make ε t).move i) k =
      2*|S.line i k| / (1-64*ε)^(k.val+1) := by
    change 2 * |S.line i k / (1-64*ε)^(k.val+1)| = _
    rw [abs_div,abs_of_pos (pow_pos he.survive _),mul_div_assoc]
  have hr (k) : normRow (t i) k ≤ rate ((S.make ε t).move i) k := by
    rw [hh,le_div_iff₀ (pow_pos he.survive _)]
    have hp : 0 ≤ normRow (t i) k := sum_nonneg fun _ _ => abs_nonneg _
    exact (mul_le_of_le_one_right hp (he.lag k).2).trans
      (by linarith [(ht i hi k).2,abs_nonneg (S.line i k)])
  refine ⟨fun k => (ht _ hi k).1,hr,?_⟩
  calc
    _ ≤ ∑ k, 2 * (2*|S.line i k| / (99/100)) := by
      refine sum_le_sum fun k _ => ?_
      have hu : rate ((S.make ε t).move i) k ≤ 2*|S.line i k| / (99/100) := by
        rw [hh]
        exact div_le_div_of_nonneg_left (by positivity) (by norm_num) (he.lag k).1
      linarith [hr k]
    _ ≤ 1 := by rw [← mul_sum];linarith [h.input_size i hi]

end Table
end Competing.Memory
