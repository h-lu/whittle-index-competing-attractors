module
public import Solutions.Timed.Interior

/-! In every repetition the payload provides the target fraction
up to rounding, two fixed bits, and the prescribed margins. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Filter Topology
namespace Competing.Calendar.Machine.Timed
variable {w : ℕ → ℝ} {i j k l a b c m n d r s t K B : ℕ} {p q ε E F : ℝ}

def fraction (a : Bool) (e s : ℕ) :=
  if a then (Tape.h e s:ℝ) else 1-(Tape.h e s:ℝ)
def count (a : Bool) (e s : ℕ) :=
  if a then desired s e else s-desired s e
def offset (a : Bool) (e s : ℕ) := if a then 2 else 2+desired s e

theorem fraction_unit (a e s) : fraction a e s ∈ Set.Icc (0:ℝ) 1 := by
  have hl : (0:ℝ) ≤ Tape.h e s := by exact_mod_cast ((Tape.h_bounds e).1 s).1
  have hu : (Tape.h e s:ℝ) ≤ 1 := by exact_mod_cast ((Tape.h_bounds e).1 s).2
  cases a <;> simp only [fraction,Bool.false_eq_true,ite_true,ite_false] <;> constructor <;> linarith

theorem fraction_sum (a e s) : fraction a e s + fraction (!a) e s = 1 := by
  cases a <;> simp [fraction]

theorem count_lower (a e) (s : ℕ) : ((s:ℝ)+2)*fraction a e s ≤ count a e s + 3 := by
  have hu := (fraction_unit a e s).2
  have h := abs_le.mp (desired_error s e)
  cases a <;> simp only [count,fraction,Bool.false_eq_true,ite_true,ite_false,
    Nat.cast_sub (desired_le s e)] at * <;> linarith

theorem payload_size (a e s) : offset a e s + count a e s ≤ s+2 := by
  have := desired_le s e
  cases a <;> simp [count,offset] <;> omega

theorem payload_symbol {a e} (hi : offset a e s ≤ i) (hu : i < offset a e s+count a e s) :
    Timer.digitAt e s i = a := by
  cases a <;> simp [offset,count,Timer.digitAt] at * <;> omega

theorem payload_lower {v e} (a) (hs : 0 < s) (hj : j < repetitions s)
    (hd : 0 < d) (hv : chosen s v = encoded (desired s e))
    (hw : ∀ t, 0 ≤ w t) (hon : ∀ t, Holds d K v t a → 1 ≤ w t) :
    (count a e s:ℝ)*weight s*d-2*K*d ≤ mass w (beginWord s j*d) (beginWord s (j+1)*d) := by
  apply trimmed hw (payload_size a e s)
  intro t ht
  apply hon
  intro l hl hu
  refine window_holds hd hs ht (fun i hi hg k hk => ?_) hl hu
  rw [atHold v hs hj (hg.trans_le (payload_size a e s)) hk hv,payload_symbol hi hg]

theorem period_lower {v e} (a) (hs : 0 < s) (hj : j < repetitions s)
    (hd : 0 < d) (hv : chosen s v = encoded (desired s e))
    (hw : ∀ t, 0 ≤ w t) (hon : ∀ t, Holds d K v t a → 1 ≤ w t)
    (hk : 2*K ≤ weight s) (he : 4 ≤ ((s:ℝ)+2)*ε) (hp : p ≤ fraction a e s+ε) :
    ((period s*d:ℕ):ℝ)*(p-2*ε) ≤ mass w (beginWord s j*d) (beginWord s (j+1)*d) := by
  have h : ((s:ℝ)+2)*(p-2*ε) ≤ (count a e s:ℝ)-1 := by nlinarith [count_lower a e s]
  apply le_trans _ (payload_lower a hs hj hd hv hw hon)
  have h' : 2*(K:ℝ) ≤ weight s := by exact_mod_cast hk
  unfold period
  push_cast
  linarith [mul_le_mul_of_nonneg_right h (show 0 ≤ (weight s:ℝ)*d by positivity),
    mul_le_mul_of_nonneg_right h' (show 0 ≤ (d:ℝ) by positivity)]

theorem anchor_lower (a : Bool) (hs : 0 < s) (hj : j < repetitions s)
    (hd : 0 < d) (hw : ∀ t, 0 ≤ w t) (hon : ∀ t, (∀ v, Holds d K v t a) → 1 ≤ w t) :
    (weight s:ℝ)*d-2*K*d ≤ mass w (beginWord s j*d) (beginWord s (j+1)*d) := by
  have ht := trimmed (a := if a then 0 else 1) (b := 1) (s := s) (j := j) (d := d)
    (K := K) hw (by split <;> omega) (by
      intro t h
      apply hon
      intro v l hl hu
      refine window_holds hd hs h (fun i hi hg k hk => ?_) hl hu
      rw [show i = (if a then 0 else 1) by omega,fixed_hold v hs hj a hk])
  simpa using ht

theorem anchor_period (a : Bool) (hs : 0 < s) (hj : j < repetitions s)
    (hd : 0 < d) (hw : ∀ t, 0 ≤ w t) (hon : ∀ t, (∀ v, Holds d K v t a) → 1 ≤ w t)
    (hk : 4*K ≤ weight s) (hr : s ≤ r+1) :
    ((period s*d:ℕ):ℝ)*1 ≤
      mass (fun t => 2*((r:ℝ)+3)*w t) (beginWord s j*d) (beginWord s (j+1)*d) := by
  have ht := anchor_lower a hs hj hd hw hon
  have hh : 4*(K:ℝ) ≤ weight s := by exact_mod_cast hk
  have h : (weight s:ℝ)*d ≤ 2 * mass w (beginWord s j*d) (beginWord s (j+1)*d) := by
    nlinarith
  have hu : (s:ℝ)+2 ≤ (r:ℝ)+3 := by exact_mod_cast (show s+2 ≤ r+3 by omega)
  rw [mass,← mul_sum,← mass,period]
  push_cast
  linarith [mul_le_mul_of_nonneg_right hu (show 0 ≤ (weight s:ℝ)*d by positivity),
    mul_le_mul_of_nonneg_left h (show 0 ≤ (r:ℝ)+3 by positivity)]

end Competing.Calendar.Machine.Timed
