module
public import Solutions.Window.Silence

/-! Explicit rational bounds for the two finite margins. The first
depends only on n. The second is fixed once λ is chosen. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
namespace Competing.Calendar
variable {n : ℕ} {B : Board n} {κ : ℝ}

def inverseScale (n : ℕ) := 10^15 * (window n + 1) * (span n + 1)
def precision (n : ℕ) := 1/(inverseScale n:ℚ)
def count (n : ℕ) := 8000*inverseScale n
def tolerance (n : ℕ) := precision n / (10000 * (window n + burn n (count n) + 1:ℚ))

theorem scale_pos (n : ℕ) : 0 < inverseScale n := by unfold inverseScale;positivity

theorem precision_pos (n : ℕ) : 0 < precision n := by
  unfold precision;have := scale_pos n;positivity

theorem tolerance_pos (n : ℕ) : 0 < tolerance n := by
  unfold tolerance;have := precision_pos n;positivity

theorem fixed (he : B.error κ ≤ (tolerance n:ℝ)) :
    Stable B κ (precision n:ℝ) (count n) := by
  have hp : 0 < (precision n:ℝ) := Rat.cast_pos.mpr (precision_pos n)
  have hh : B.error κ * (10000 * ((window n:ℝ)+burn n (count n)+1)) ≤ (precision n:ℝ) := by
    rw [tolerance] at he;push_cast at he
    exact (le_div_iff₀ (by positivity)).mp he
  have ha : B.error κ ≤ (precision n:ℝ)/10000 := by
    rcases le_or_gt (B.error κ) 0 with hz|hz
    · linarith
    linarith [mul_nonneg hz.le (Nat.cast_nonneg (α := ℝ) (window n)),
      mul_nonneg hz.le (Nat.cast_nonneg (α := ℝ) (burn n (count n)))]
  refine ⟨⟨hp,?_,by linarith,?_⟩,?_⟩
  · rw [count,precision]
    push_cast
    have hs : 0 < (inverseScale n:ℝ) := by exact_mod_cast scale_pos n
    field_simp;linarith
  · push_cast
    rcases le_or_gt (B.error κ) 0 with hz|hz
    · exact (mul_nonpos_of_nonpos_of_nonneg hz (by positivity)).trans_lt (by positivity)
    linarith
  have hi : (precision n:ℝ) * (10^15 * ((window n:ℝ)+1)*((span n:ℝ)+1)) = 1 := by
    rw [precision,inverseScale];push_cast
    field_simp;norm_num
  unfold Board.tol
  have he' : B.error κ ≤ (precision n:ℝ) := by linarith
  have hv := mul_le_mul_of_nonneg_left he' (by positivity : 0 ≤ (window n:ℝ)+1)
  linarith

def rounds (w : ℚ) := ⌈2000000000000 / w⌉₊
def allowance (n : ℕ) (w : ℚ) :=
  min (w/1000000000000) (1/(2000*((danger n (rounds w):ℚ)+1)))

theorem allowance_pos (n) {w : ℚ} (hw : 0 < w) : 0 < allowance n w := by
  unfold allowance;exact lt_min (by positivity) (by positivity)

theorem narrow (hw : 0 < B.lam) (hκ : 0 ≤ κ) (hδ : 0 ≤ B.δ)
    (he : 2*(B.δ:ℝ)+κ ≤ (allowance n B.lam:ℝ)) :
    Narrow B κ (rounds B.lam) := by
  have hp : 0 < (B.lam:ℝ) := Rat.cast_pos.mpr hw
  have hd : 0 ≤ (B.δ:ℝ) := Rat.cast_nonneg.mpr hδ
  rw [allowance] at he
  push_cast at he
  have hh := le_min_iff.mp he
  constructor
  · have hj := (div_le_iff₀ hw).mp (Nat.le_ceil (2000000000000/B.lam))
    have hj' : (2000000000000:ℝ) ≤ (rounds B.lam:ℝ)*B.lam := by
      simpa [rounds] using (Rat.cast_le (K := ℝ)).mpr hj
    rw [Schedule.η];push_cast;linarith
  · rw [Schedule.η];push_cast;linarith [hh.1]
  have h1 := (le_div_iff₀ (by positivity)).mp hh.2
  linarith

end Competing.Calendar
