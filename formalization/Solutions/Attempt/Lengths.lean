module
public import Solutions.Attempt.Mesh

/-! A deterministic block count rounded upwards, with simultaneous padding and error bounds on the date scales. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Function
open scoped Classical
namespace Competing

open Memory Memory.Node Colony
open Background Noise
namespace Attempt
variable {m p N K t u : ℕ} {P : Plan m p}

variable {a b s j l d : ℕ} {init : Bool} {R Q : ℕ → Prop} {x : Row m p N} {z w : Film m p N}

open Calendar Island
variable {n T : ℕ} {B : Board n} {ε : ℚ} {θ : Trim n} {κ η r : ℝ}
local notation "A" => B.table.make ε θ
local notation "D" => (B.δ:ℝ)
local notation "W" => raw n D ε N
local notation "R₀" => Colony.residue n d

variable {e : Film (2*n) (memory n) N}
local notation "X" => probe A d a init K e
local notation "Y" => probe A d b init K e
local notation "π₁" => policy (m := 2*n) (p := memory n) (N := N) R₀ a init K
local notation "π₂" => policy (m := 2*n) (p := memory n) (N := N) R₀ b init K

variable {H g k : ℕ} {F : Finset ℕ}
open Scale
variable (h : Scene B ε θ κ η r)
local notation "μ" => reel h.legal N T
local notation "ρ" => h.prob N (ite (init = true) (N-K) K)
local notation "ℓ" => period n
local notation "G" => Scale.guard D ε N
local notation "ζ" => (2*fade A ((D/100)^2/4) N)


namespace Short
open Scale Filter
variable {v c : ℝ}
def unit (N : ℕ) := (N:ℝ)⁻¹
def blocks (N : ℕ) (v : ℝ) := ⌈unit N/v⌉₊
def horizon (n : ℕ) (δ ε : ℝ) (N : ℕ) (v : ℝ) :=
  blocks N v * (raw n δ ε N + warm n)
local notation "x₀" => unit N
local notation "w₀" => waitRate κ ε
local notation "r₀" => rare D ε
local notation "j₀" => blocks N v
local notation "H₀" => horizon n D ε N v

theorem unit_pos (hn : 0 < N) : 0 < x₀ := inv_pos.mpr (Nat.cast_pos.mpr hn)
theorem unit_le (hn : 0 < N) : x₀ ≤ 1 :=
  inv_le_one_of_one_le₀ (by exact_mod_cast hn : 1 ≤ (N:ℝ))
theorem floorUnit : Lower unit 0 := by
  have := Upper.size.inverse (by filter_upwards [eventually_gt_atTop 0] with n h;positivity)
  rwa [neg_zero] at this
theorem small (hc : c < 0) (k : ℕ) : ∀ᶠ N in atTop, E c N ≤ (unit N)^k :=
  floorUnit.pow k (by simpa using hc)
theorem many (hv : 0 < v) : x₀ ≤ j₀*v :=
  (div_le_iff₀ hv).mp (Nat.le_ceil _)
theorem few (hn : 0 < N) (hv : 0 < v) : j₀*v ≤ x₀+v := by
  have hp := unit_pos hn
  have hh := mul_le_mul_of_nonneg_right
    (Nat.ceil_lt_add_one (show 0 ≤ x₀/v by positivity)).le hv.le
  rwa [add_mul,one_mul,div_mul_cancel₀ _ hv.ne'] at hh
theorem max_count (hn : 0 < N) (_hc : 0 < c) (hv : E (-c) N ≤ v) :
    (j₀:ℝ) ≤ E c N+1 := by
  have hx := unit_pos hn
  have hp := (Scale.pos ..).trans_le hv
  refine (Nat.ceil_lt_add_one (show 0 ≤ x₀/v by positivity)).le.trans (add_le_add_left ?_ _)
  rw [div_le_iff₀ hp]
  refine (unit_le hn).trans ?_
  rw [Scale.minus] at hv
  rw [mul_comm]
  exact (inv_le_iff_one_le_mul₀ (Scale.pos ..)).mp hv

include h

theorem narrow : ∀ᶠ N in atTop, (Scale.guard D ε N) < (raw n D ε N) ∧
    ((Scale.guard D ε N):ℝ) + warm n ≤ (unit N)*(((raw n D ε N):ℝ)-(Scale.guard D ε N)) := by
  have hp := h.rates.pos
  have h₁ := h.rates.guard_upper
  have h₂ := (Upper.const (Nat.cast_nonneg (α := ℝ) (warm n))).lift (half_pos hp).le
  have hh := Upper.size.mul (h₁.add h₂)
  rw [zero_add] at hh
  filter_upwards [(hh.add h₁).lt (raw_lower n D ε) (by linarith),eventually_gt_atTop 0]
    with N he hn
  have hm : 0 ≤ (N:ℝ)*(((Scale.guard D ε N):ℝ)+warm n) := by positivity
  refine ⟨Nat.cast_lt.mp (by linarith : ((Scale.guard D ε N):ℝ) < (raw n D ε N)),?_⟩
  rw [unit,le_inv_mul_iff₀ (by positivity)]
  linarith

theorem length (a : ℕ) : ∀ᶠ N in atTop, ∀ v : ℝ, E (-w₀) N ≤ v →
    (↑(a+horizon n D ε N v + (raw n D ε N)) : ℝ) ≤ E (2*w₀) N := by
  have hp := h.rates.pos
  have hq : 0 < w₀ := by linarith [h.rates.less]
  have ha := (Upper.const (Nat.cast_nonneg (α := ℝ) a)).lift hp.le
  have hw := (Upper.const (Nat.cast_nonneg (α := ℝ) (warm n))).lift hp.le
  have hj := (Upper.exp w₀).add ((Upper.const zero_le_one).lift hq.le)
  have hk := hj.mul (h.raw_upper.add hw)
  have hv := ((ha.lift (by linarith)).add hk).add (h.raw_upper.lift (by linarith))
  filter_upwards [hv.bound (by linarith [h.rates.less] : w₀ + speed D ε < 2*w₀),eventually_gt_atTop 0]
    with N he hn v hv
  unfold horizon;push_cast
  exact le_trans (add_le_add_left (add_le_add_right (mul_le_mul_of_nonneg_right
    (max_count hn hq hv) (by positivity)) _) _) he

end Short

end Attempt
end Competing
