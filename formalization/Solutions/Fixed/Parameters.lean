module
public import Solutions.Fixed.Runs

/-! A rational initialization for the search for one plant. The two error
thresholds and the smallness bound for the reset are also rational here.
All these choices precede the search for the tilted laws and the pulse. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
namespace Competing.Calendar.Discovery
open Memory Scale
variable {n : ℕ} {L : Layout n} {w κ δ η r b : ℚ}

def weight (n : ℕ) : ℚ := 1 + ((memory n : ℚ)+1)*((2*n:ℚ)+3)^2
def margin (n : ℕ) : ℚ := 64*((memory n:ℚ)+2)
def cap (n : ℕ) (κ η : ℚ) : ℚ := ((η / margin n)^2 / (4*margin n)) / κ^2

theorem weight_eq (n) : (weight n:ℝ) = Empirical.weight n := by
  simp only [weight,Empirical.weight,Empirical.sizeError,Empirical.factor]
  push_cast
  rfl

theorem cap_eq (n) (κ η : ℚ) :
    (cap n κ η:ℝ) = Background.rate (memory n) η / (κ:ℝ)^2 := by
  simp only [cap,margin,Background.rate,Chance.rate,Background.limit]
  push_cast
  rfl

structure Bounds (L : Layout n) (w κ δ η r b : ℚ) : Prop where
  tuned : Kick.Tuned L w κ δ
  pos : 0 < b
  one : κ ≤ 1
  precise : Empirical.weight n * η ≤ (δ:ℝ)/1000
  small : (η:ℝ) ≤ (δ:ℝ)/1000
  rates : ∀ e : ℚ, 0 < e → e < b → Rates n δ κ e η r

theorem bounds (h : Kick.Tuned L w κ δ) (hk : κ ≤ 1)
    (hd : δ < κ^2 / (10000*blockLen n))
    (hr : 0 < r) (hr' : r < δ/30) (hc : r < δ^2/10000000/(5000*blockLen n))
    (he : 0 < η) (he' : η < δ/1000 / weight n) (hv : η < r/16) :
    Bounds L w κ δ η r (cap n κ η) := by
  have hm : 0 < (blockLen n:ℚ) := Nat.cast_pos.mpr (block_pos n)
  have hw : 1 ≤ weight n := by
    unfold weight
    exact le_add_of_nonneg_right (by positivity)
  have ht := (lt_div_iff₀' (zero_lt_one.trans_le hw)).mp he'
  have hη : η ≤ δ/1000 := (le_mul_of_one_le_left he.le hw).trans ht.le
  have hp := h.error
  have hb : 0 < cap n κ η := by unfold cap margin;positivity
  refine ⟨h,hb,hk,?_,?_,fun e he₁ he₂ => ?_⟩
  · rw [← weight_eq]
    exact_mod_cast ht.le
  · exact_mod_cast hη
  obtain ⟨hj,hi⟩ := lt_min_iff.mp h.small
  refine ⟨⟨Rat.cast_pos.mpr h.delta,?_⟩, Rat.cast_lt.mpr hi,Rat.cast_pos.mpr he₁,
    Rat.cast_pos.mpr he,⟨Rat.cast_pos.mpr hr,?_,?_⟩,?_,?_,?_⟩
  · simpa using (Rat.cast_lt (K := ℝ)).mpr (lt_min_iff.mp hj).1
  · exact_mod_cast (show 30*r ≤ δ by linarith)
  · exact_mod_cast (show 8*η ≤ r/2 by linarith)
  · exact_mod_cast ((lt_div_iff₀' (by positivity)).mp hd).le
  · exact_mod_cast ((lt_div_iff₀' (by positivity)).mp hc).le
  have hu := Rat.cast_lt (K := ℝ) |>.mpr he₂
  rw [cap_eq] at hu
  exact ((lt_div_iff₀' (pow_pos (Rat.cast_pos.mpr hp) 2)).mp hu).le

def width (L : Layout n) := reduce L.cap (Kick.bound L)
def error (n : ℕ) (w : ℚ) := reduce (kmax n w) 1
def drift (n : ℕ) (w κ : ℚ) := reduce (dmax w κ) (κ^2 / (10000*blockLen n))
def offset (n : ℕ) (δ : ℚ) := reduce (δ/30) (δ^2/10000000/(5000*blockLen n))
def precisionQ (n : ℕ) (δ r : ℚ) := reduce (δ/1000 / weight n) (r/16)

theorem start (L : Layout n) :
    let w := width L
    let κ := error n w
    let δ := drift n w κ
    let r := offset n δ
    let η := precisionQ n δ r
    Bounds L w κ δ η r (cap n κ η) := by
  intro w κ δ r η
  have hm : 0 < (blockLen n:ℚ) := Nat.cast_pos.mpr (block_pos n)
  have hu : 0 < weight n := by unfold weight;positivity
  obtain ⟨hw,h₁,h₂⟩ := reduced L.cap_pos (Kick.bound_pos L)
  obtain ⟨hk,h₃,h₄⟩ := reduced (kmax_pos n hw) zero_lt_one
  obtain ⟨hd,h₅,h₆⟩ := reduced (dmax_pos hw hk)
    (show 0 < κ^2 / (10000*blockLen n) from div_pos (pow_pos hk 2) (by positivity))
  have hd' : 0 < δ := hd
  obtain ⟨hr,h₇,h₈⟩ := reduced (show 0 < δ/30 by positivity)
    (show 0 < δ^2/10000000/(5000*blockLen n) by positivity)
  have hr' : 0 < r := hr
  obtain ⟨he,h₉,h₁₀⟩ := reduced (show 0 < δ/1000 / weight n by positivity)
    (show 0 < r/16 by positivity)
  exact bounds ⟨⟨hw,h₁,hk,h₃,hd,h₅⟩,h₂⟩ h₄.le h₆ hr h₇ h₈ he h₉ h₁₀

end Competing.Calendar.Discovery
