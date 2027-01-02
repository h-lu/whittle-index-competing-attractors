module
public import Solutions.Coupling.Exact

/-! Nominal margins force exact actual actions, including on an empirical row at a crossing date. -/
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

open Calendar
variable {n a d T : ℕ} {κ : ℝ} {B : Board n} {ε : ℚ} {θ : Trim n}
  {x : Row (2*n) (memory n) b.N}
  {z : Film (2*n) (memory n) b.N}
local notation "A" => B.table.make ε θ
local notation "D" => (B.δ:ℝ)
local notation "β₀" => Hardware.β (B.apparatus ε θ) b.alpha
local notation "X" => actual A b x z
local notation "Vₜ" => v A b x z
local notation "Yₜ" => y A b x z

open Island
variable {init : Bool}
local notation "R" => Colony.residue n d
local notation "Y" => probe A d a init b.K z
local notation "π₀" => policy (m := 2*n) (p := memory n) (N := b.N) R a init b.K

open Calendar.Logic.Table.Frame
variable {s l r j : ℕ}
local notation "J" => rounds B.lam
local notation "L" => period n
local notation "H" => half n
local notation "S" => Calendar.span n

namespace Run
variable (h : Run B ε θ κ η b T z)
include h

theorem tight : 2*κ ≤ (B.lam:ℝ)/10000 := by
  have hh := h.narrow.bias
  rw [Schedule.η] at hh
  push_cast at hh
  linarith [h.fit.built.valid.lam,h.fit.built.valid.delta.1]

theorem responsive (ht : start n ≤ t) (hu : t ≤ T) {i : Fin b.N} {j : Fin n}
    (hi : X t i = ctrl (gate j)) (ha : take b.K (X t) i = false) :
    -1/4 < B.raw j (Yₜ t) := by
  let U := (A).device
  let f := U.measured (point b (X t))
  have he : tail U.w (gate j) = B.start j := B.tail_gate j
  have hp := passive h.fit.legal (gate_ref j) hi ha
  change tail f (gate j) < Yₜ t at hp
  have hl : |tail f (gate j) - tail U.w (gate j)| ≤ D/1000 := by
    rw [tail,tail,← sum_sub_distrib]
    exact (sum_le h.fit.pos.le (width b _ h.fit.legal (h.precise ht hu))).trans
      ((mul_le_mul_of_nonneg_right (weight_large n) h.fit.pos.le).trans h.small)
  rw [he] at hl
  rw [Board.raw,lt_div_iff₀ h.fit.built.valid.lam]
  linarith [(abs_le.mp hl).1,h.kappa,h.tight,h.positive]

theorem no_effect (ht : start n + S ≤ t) (hu : t ≤ T)
    (ho : ∀ (k : Step n) (i : Fin n), 81/10 ≤ Yₜ (back t k) → B.W.slope i k ≠ 0 →
      B.raw i (Yₜ (back t k)) ≤ -1/4) :
    noEffect (b := b) B X b.K t := by
  intro k i j hi hj ha
  rcases Calendar.block (show j ≤ d0 (2*n) from of_decide_eq_true hj) with
    rfl|⟨l,rfl⟩|⟨l,rfl⟩
  · rw [B.end_line]
  · rw [B.flat_line]
  rw [B.gate_line]
  have hh := back_bounds t k (by omega)
  by_contra hn
  exact (h.responsive (by omega) (by omega) hi ha).not_ge
    (ho k l (h.raised (by omega) (by omega) hi ha) hn)

theorem near_rise (ht : start n ≤ t) (hu : t ≤ T) :
    (rise (X t) b.K → 64/100 ≤ Vₜ t) ∧
    (¬rise (X t) b.K → Vₜ t ≤ 66/100) ∧
    (¬fall (X t) b.K → 34/100 ≤ Vₜ t) := by
  have hw := abs_le.mp (h.cap_close (x := x) ht hu)
  have hh := h.fit.small
  have hp := h.fit.built.valid.delta.2
  rw [rise_iff h.fit.mass,fall_iff h.fit.mass]
  change (_ → 64/100 ≤ clip 1 (-Yₜ t)) ∧
    (_ → clip 1 (-Yₜ t) ≤ 66/100) ∧ (_ → 34/100 ≤ clip 1 (-Yₜ t))
  have hy : Yₜ t = signal A b.K (X t) := rfl
  unfold clip
  refine ⟨fun h₁ => le_min (by norm_num) (le_max_of_le_left ?_),
    fun h₂ => (min_le_right ..).trans (max_le ?_ (by norm_num)),
    fun h₃ => le_min (by norm_num) (le_max_of_le_left ?_)⟩ <;>
    linarith [hw.1,hw.2]

end Run

end Empirical
end Competing
