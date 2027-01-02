module
public import Solutions.Strike.Repeat
public import Solutions.Timing.Intervals

/-! The successful finite prefix and a coarse global bound control all later periods with a tolerance doubling per period. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Function
open scoped Classical
namespace Competing

open Memory Memory.Node Colony
open Empirical
namespace Innovation
variable {m p N K t u : ℕ} {P : Plan m p}

variable {b : Budget} {η : ℝ}

variable {Ω : Type} {T : ℕ} {μ : Chance Ω} {h : P.Admissible} {X : Ω → ℕ → Row m p b.N}



open Real Chance
variable {a s i j k l r n L H : ℕ} {c B D A ε : ℝ} {v : ℕ → ℝ} {d : Ω → Prop}
local notation "e₀" => error P b
local notation "X₀" => fun z => error P b (X z)
local notation "M₀" => (size m p:ℝ)
local notation "J" => jump m p

local notation "runs" => streak (m := m) (p := p) b
local notation "ball" => hits (m := m) (p := p) b
local notation "calms" => calm (m := m) (p := p) b

namespace Trials
local notation "ready" => block (m := m) (p := p) b
local notation "empty₀" => missed (m := m) (p := p) b
local notation "good" => success (m := m) (p := p) b

local notation "past₀" => fun n z => empty₀ ((X₀) z) a L D B n
local notation "current₀" => fun n z => ready ((X₀) z) a L D B n
local notation "win" => fun n z => good ((X₀) z) a L D B n k
local notation "first₀" => fun n z => (past₀) n z ∧ (current₀) n z
local notation "rate₀" => (floor c D)^(2002*L)
local notation "cost₀" => (L:ℝ)*(2*M₀ / B^2)

variable {e : ℕ → V (size m p)}

def aim (s L : ℕ) (x : ℝ) (u : ℕ) :=
  if s*L < u ∧ u ≤ (s+1)*L then x else 0

theorem period_ball (hh : ready e a L D B i)
    (hc : calms e (base a (i+1)*L) L (k-base a (i+1)) B)
    (hb : 1 ≤ B) (hs : base a (i+1) + Timing.half k ≤ k)
    (hp : (k:ℝ) ≤ 2^Timing.half k)
    (hq : base a i ≤ j) (hl : t < L)
    (hv : ‖e (j*L+t+1)‖ ≤ Timing.error b.N k) :
    Signal.Ball (e (j*L+t+1)) (if j = target a i then D*Timing.σ b.N else 0)
      (B*Timing.σ b.N * 2^(j-target a i)) := by
  have hσ := Timing.sigma_pos b.N_pos
  have hB : 0 < B := by linarith
  have hr := base_next a i
  have h₁ := Nat.mul_le_mul_right L hq
  have h₂ : j*L+t < (j+1)*L := by rw [Nat.succ_mul];omega
  rcases le_or_gt j (target a i) with hj|hj
  · have he := hh (j*L+t) (by omega) (by
      rw [base_add,hr];exact h₂.trans_le (Nat.mul_le_mul_right _ (by omega)))
    have h₃ : shift a i L D (j*L+t) = if j = target a i then D else 0 := by
      unfold shift
      rcases hj.eq_or_lt with rfl|ht
      · simp
      have hu := h₂.trans_le (Nat.mul_le_mul_right L (show j+1 ≤ target a i from ht))
      simp [not_le.mpr hu,ht.ne]
    rw [h₃] at he
    simpa [Nat.sub_eq_zero_of_le hj,ite_mul] using unscale he
  rw [ite_eq_right (ne_of_gt hj)]
  apply Signal.Ball.zero
  rcases lt_or_ge j k with hj'|hj'
  · have ht := hc (j-base a (i+1)) (by omega) t hl
    rw [← add_mul,Nat.add_sub_of_le (by omega : base a (i+1) ≤ j)] at ht
    have hu := unscale ht
    rw [zero_mul,Signal.Ball,zero_smul,sub_zero] at hu
    refine hu.trans ?_
    rw [mul_right_comm B (Timing.σ b.N)]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by omega)) hB.le) hσ.le
  have hw := (Nat.cast_le (α := ℝ)).mpr (Timing.root_bound k)
  have ht := (hw.trans hp).trans (pow_le_pow_right₀ (by norm_num)
    (show Timing.half k ≤ j-target a i by omega))
  apply hv.trans
  rw [Timing.error,mul_assoc,mul_left_comm B]
  exact mul_le_mul_of_nonneg_left (ht.trans (le_mul_of_one_le_left (by positivity) hb)) hσ.le

theorem interval (hh : ready e a L D B i)
    (hc : calms e (base a (i+1)*L) L (k-base a (i+1)) B)
    (hb : 1 ≤ B) (hs : base a (i+1) + Timing.half k ≤ k)
    (hp : (k:ℝ) ≤ 2^Timing.half k) (hL : 0 < L)
    (ht : base a i * L < u) (hu : u ≤ (l+1)*L)
    (hv : ‖e u‖ ≤ Timing.error b.N k) :
    Signal.Ball (e u) (aim (target a i) L (D*Timing.σ b.N) u)
      (B*Timing.σ b.N * 2^(l-target a i)) := by
  let j := (u-1)/L
  let t := (u-1)%L
  have hj : base a i ≤ j := (Nat.le_div_iff_mul_le hL).mpr (by omega)
  have hl : j ≤ l := Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hL).mpr (by change u-1 < (l+1)*L;omega))
  have he : j*L+t+1 = u := by
    unfold j t;rw [Nat.div_add_mod' (u-1) L];omega
  have hf := period_ball hh hc hb hs hp hj (Nat.mod_lt _ hL) (by rw [he];exact hv)
  rw [he] at hf
  have ha (s : ℕ) : s*L < u ↔ s ≤ j := by
    unfold j;rw [Nat.le_div_iff_mul_le hL];omega
  have hd : target a i * L < u ∧ u ≤ (target a i+1)*L ↔ j = target a i := by
    rw [← not_lt,ha,ha];omega
  simp only [aim,hd,Signal.Ball] at hf ⊢
  apply hf.trans
  have := Timing.sigma_pos b.N_pos
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity)

theorem aim_at {s j : ℕ} (D : ℝ) (hr : 0 < t) (hu : t ≤ L) :
    aim s L D (j*L+t) = if j = s then D else 0 := by
  have ha (l : ℕ) : l*L < j*L+t ↔ l ≤ j := by
    constructor
    · intro hl
      by_contra! hh
      have he := Nat.mul_le_mul_right L (show j+1 ≤ l from hh)
      rw [Nat.succ_mul] at he;omega
    intro hj
    have := Nat.mul_le_mul_right L hj
    omega
  have hd : s*L < j*L+t ∧ j*L+t ≤ (s+1)*L ↔ j = s := by rw [← not_lt,ha,ha];omega
  simp only [aim,hd]

end Trials

end Innovation
end Competing
