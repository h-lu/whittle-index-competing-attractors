module
public import Solutions.Attempt.Scale

/-! Block-scale bounds on upward exits, primary descents and exceptions. All probabilities use the same physical film and the same cutoff. -/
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
local notation "x₀" => unit N
local notation "w₀" => waitRate κ ε
local notation "r₀" => rare D ε
local notation "j₀" => blocks N v
local notation "H₀" => horizon n D ε N v

local notation "r₁" => h.prob N K
local notation "H₁" => horizon n D ε N r₁
local notation "M₁" => blocks N r₁

structure Slice (h : Scene B ε θ κ η r) (N K a T : ℕ) : Prop where
  fitted : Fit B ε θ N K η
  large : Sound B ε θ κ η r N
  quota : K ≤ N
  start : warm n ≤ a
  bounds : E (-(waitRate κ ε)) N ≤ h.prob N K ∧ h.prob N K ≤ E (-(rare D ε)) N
  down : h.prob N (N-K) ≤ h.prob N K * unit N
  full : a+horizon n D ε N (h.prob N K)+raw n D ε N ≤ T
  end_time : (T:ℝ) ≤ E (2*waitRate κ ε) N

namespace Slice
variable {h} (q : Slice h N K a T)
include q

theorem shape : Mesh x₀ r₁ W G (warm n) M₁ ζ (failure A η N T) :=
  q.large.mesh _ q.bounds.1 q.bounds.2 T q.end_time

theorem room : G < W := Nat.cast_lt.mp q.shape.room

theorem broad : W ≤ H₁ := by
  have hx := q.shape.pos
  have hv := q.shape.rate
  have hj : 1 ≤ M₁ := Nat.ceil_pos.mpr (div_pos hx hv)
  exact le_trans (Nat.le_add_right ..) (Nat.le_mul_of_pos_left _ hj)

theorem fail : failure A η N T ≤ x₀^2 := by
  have hv := q.large.sizes.quality T q.end_time
  exact (le_add_of_nonneg_right
    (show 0 ≤ (T:ℝ)*(2*fade A (κ^2/4) N) by unfold fade;positivity)).trans
      (hv.trans q.large.basic)

theorem loses : (μ).pr (fun z => ¬safe A a T G K η z) ≤ 2*x₀^2 := by
  have hh := q.large.stalls T q.end_time
  exact (unsafe_prob h q.fitted q.large.sizes q.start).trans (by linarith [q.fail])

theorem edges : (μ).pr (fun z => resets A a T G K z ∧ ¬sheltered A a H₁ W K D z) ≤
    ℓ * (9*x₀^2) := by
  refine (flanks h q.fitted q.start q.full q.room q.quota).trans (mul_le_mul_of_nonneg_left ?_
    (Nat.cast_nonneg _))
  unfold horizon;push_cast
  exact q.shape.edge

theorem descent (hd : d < ℓ) :
    (μ).pr (fun z => resets A a T G K z ∧ Noise.alarm A R₀ a (a+H₁) true K z) ≤ 5*x₀^2 := by
  refine (slide h (init := true) q.fitted q.start hd q.full q.room q.quota).trans ?_
  unfold horizon;push_cast
  exact q.shape.reverse q.down

theorem below (hf : F ⊆ range ℓ) :
    F.card*x₀-8*(F.card:ℝ)^2*x₀^2 ≤ (μ).pr (any A F a (a+H₁) K) := by
  refine le_trans (q.shape.lower (Nat.cast_nonneg _)) ?_
  have := q.full
  exact pack h q.fitted q.start (by unfold horizon at this;omega) q.quota hf

theorem above (hf : F ⊆ range ℓ) :
    (μ).pr (any A F a (a+H₁) K) ≤ F.card * (x₀+4*x₀^2) + 2*x₀^2 := by
  refine le_trans (Chance.cover _ (q := fun z => resets A a T G K z ∧ any A F a (a+H₁) K z) ?_) (add_le_add ?_ q.loses)
  · exact fun z he => or_iff_not_imp_right.mpr (fun hv => ⟨(not_not.mp hv).2,he⟩)
  refine (ceiling h q.fitted q.start q.full q.room q.quota hf).trans
    (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  unfold horizon;push_cast
  exact q.shape.slide

theorem clock :
    x₀ * (W/r₁) ≤ (H₁:ℝ) ∧ (H₁:ℝ) ≤ (x₀ + 3*x₀^2)*(W/r₁) := by
  have hh := q.shape
  have hw := hh.width
  have hx := hh.pos
  have hm := hh.warm
  unfold horizon;push_cast
  rw [← mul_div_assoc,← mul_div_assoc,div_le_iff₀ hh.rate,le_div_iff₀ hh.rate]
  constructor
  · linarith [mul_le_mul_of_nonneg_right hh.many (Nat.cast_nonneg (α := ℝ) W),
      mul_nonneg (mul_nonneg hh.count hm) hh.rate.le]
  exact ((div_le_iff₀ (sub_pos.mpr hh.room)).mp hh.height).trans
    (mul_le_mul_of_nonneg_left (sub_le_self _ hh.guard) (by positivity))

theorem spill :
    (μ).pr (fun z => ¬(safe A a T G K η z ∧ sheltered A a H₁ W K D z ∧
      ∀ d, d < ℓ → ¬Noise.alarm A (Colony.residue n d) a (a+H₁) true K z)) ≤
    (2+14*(ℓ:ℝ))*x₀^2 := by
  let loss := fun d z => resets (N := N) A a T G K z ∧
    Noise.alarm A (Colony.residue n d) a (a+H₁) true K z
  have hm : (μ).pr (fun z => ∃ d ∈ range ℓ, loss d z) ≤ ℓ*(5*x₀^2) := by
    conv_rhs => rw [← card_range ℓ]
    exact Chance.all_le _ _ loss (fun _ => id) (fun _ hd => q.descent (mem_range.mp hd))
  rw [show (2+14*(ℓ:ℝ))*x₀^2 = 2*x₀^2 + (ℓ * (9*x₀^2) + ℓ*(5*x₀^2)) by ring]
  refine le_trans (Chance.cover _ (r := fun z => resets A a T G K z ∧
    ¬sheltered A a H₁ W K D z ∨ ∃ d ∈ range ℓ, loss d z) ?_)
    (add_le_add q.loses ((Chance.either _ _ _).trans (add_le_add q.edges hm)))
  intro z hz
  refine or_iff_not_imp_left.mpr fun hs => or_iff_not_imp_left.mpr fun he => ?_
  have ha := not_not.mp hs
  have hl := not_not.mp (fun hh => he ⟨ha.2,hh⟩)
  have hd : ¬∀ d, d < ℓ → ¬Noise.alarm A (Colony.residue n d) a (a+H₁) true K z :=
    fun hh => hz ⟨ha,hl,hh⟩
  push Not at hd
  obtain ⟨d,hd,hj⟩ := hd
  exact ⟨d,mem_range.mpr hd,ha.2,hj⟩

end Slice

end Short

end Attempt
end Competing
