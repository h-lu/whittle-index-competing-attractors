module
public import Solutions.Observation.Position

/-! Transfer the two possible histories and the intermediate orbit to the labelled empirical path. Three spans suffice to flush the state and scalar transients. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Function
open scoped Classical
namespace Competing

open Memory Function
namespace Calendar
open Logic Logic.Gate
namespace Relay
variable {I : Type} [Fintype I] {U : Logic.Table I} {n s t k l r u a b j T : ℕ}
  {w δ : ℚ} {β η : ℝ} {y : ℕ → ℝ} {i : Fin U.circuit.n}
  {g : Gate I}

local notation "C" => U.circuit
local notation "nn" => U.circuit.n
local notation "B" => U.circuit.layout.board w δ
local notation "L" => period nn
local notation "H" => half nn
local notation "S" => span nn
local notation "D" => (δ:ℝ)
local notation "v" => Signal.activity y
local notation "G" => Board.gates B y
local notation "O" => rows G

local notation "F" => Fin U.circuit.n → ℝ
local notation "Z" => fun t i => Board.raw B i (y (t+slot i.succ))
variable {p q z : Fin U.circuit.n → ℝ}

local notation "A" => fun j : ℕ => rows G (j*L)
local notation "Zₗ" => fun j : ℕ => pre U w δ y (j*L)
local notation "ℳ" => fun j : ℕ => Signal.activity y (j*L)
local notation "Δ" => fun j : ℕ => disturbance U w δ β y (j*L)

variable {ε : ℚ} {θ : Trim U.circuit.n} {q₀ τ : ℝ} {m : ℕ}
  {x e : ℕ → Space U.circuit.n} {d : Bool}
local notation "Ω₀" => Board.apparatus B ε θ
local notation "β₀" => Hardware.β Ω₀ q₀
local notation "Dₜ" => Signal.readings B ε θ q₀ x
local notation "Aₜ" => fun k : ℕ => rows Dₜ (k*L)

structure Physical (U : Logic.Table I) (w δ ε : ℚ) (θ : Trim U.circuit.n) (q : ℝ)
    (y : ℕ → ℝ) (x e : ℕ → Space U.circuit.n) : Prop where
  path : Signal.Path (U.circuit.layout.board w δ) ε θ q x e
  observed : ((U.circuit.layout.board w δ).apparatus ε θ).y q ∘ x = y

namespace Physical
variable (h : Physical U w δ ε θ q₀ y x e)
    (f : Course U w δ (((U.circuit.layout.board w δ).apparatus ε θ).β q₀) y T)
include h f

theorem silence (ht : 3*S < t) (hu : t ≤ T)
    (he : ∀ u, t ≤ u+2*S → u ≤ t → ‖e u‖ ≤ η)
    (hv : ∀ u, t ≤ u+3*S → u < t → v u = 0) :
    ‖x t-(Ω₀).π‖ ≤ Signal.amplify h.path.built * η := by
  refine h.path.baseline f.quota (by omega) he ?_ ?_
  · rw [h.observed];exact fun _ hl hh => hv _ (by omega) hh
  rw [h.observed]
  intro u hl hh i
  apply f.blank (by omega) (by omega)
  intro k j _
  have := back_bounds u k (by omega)
  rw [hv _ (by omega) (by omega)];norm_num

theorem tracking (hs : Single nn y T) (hc : Cycle (C).layout w δ ε θ q₀ p)
    (ht : 3*S < t) (hu : t ≤ T) (hl : a*L+3*S ≤ t) (hb : t ≤ (b+1)*L)
    (he : ∀ u, t ≤ u+2*S → u ≤ t → ‖e u‖ ≤ η)
    (hv : ∀ j, a ≤ j → j ≤ b → (ℳ) j = 1)
    (hx : ∀ j, a ≤ j → j ≤ b → ∀ i, |(A) j i - p i| ≤ η) :
    ‖x t - orbit (C).layout w δ ε θ q₀ p t‖ ≤ Signal.amplify h.path.built * η := by
  refine Signal.orbit_bound h.path hc (by omega) he ?_ ?_
  · rw [h.observed]
    intro u h₁ h₂
    exact hs.aligned (by omega) (by omega) (by omega) hv
  rw [h.observed]
  intro u h₁ h₂
  exact f.mask_error hc.scalar.spacing hs (by omega) (by omega) (by omega) (by omega)
    ((norm_nonneg _).trans (he _ (by omega) le_rfl)) hv hx

theorem challenge {z : ℕ → ℝ} (hr : Empirical.Rival U w δ (Signal.activity z) z s)
    (hy : y = atTime z s) (ht : Course.clearing δ * L + 3*S ≤ t) (hu : t+L ≤ T)
    (he : ∀ u, t ≤ u+2*S → u ≤ t → ‖e u‖ ≤ η) :
    ‖x t-(Ω₀).π‖ ≤ Signal.amplify h.path.built * η := by
  have hp : 0 < Course.clearing δ * L := Nat.mul_pos
    (by unfold Course.clearing;omega) (length_pos _)
  exact h.silence f (by omega) (by omega) he
    fun u hl hh => f.cleared hr hy (by omega) (by omega)

omit f
theorem off (hd : Decision U w δ β₀ y T a b η m false)
    (ht : (m+2*wait δ+5)*L + 3*S ≤ t) (hu : t ≤ T) (hb : t ≤ (b+1)*L)
    (he : ∀ u, t ≤ u+2*S → u ≤ t → ‖e u‖ ≤ η) :
    ‖x t-(Ω₀).π‖ ≤ Signal.amplify h.path.built * η := by
  have hp : 0 < (m+2*wait δ+5)*L := Nat.mul_pos (by omega) (length_pos _)
  refine h.silence hd.course (by omega) hu he ?_
  intro u hl hh
  by_contra hn
  obtain ⟨j,rfl⟩ := origin (hd.single u (by omega) ((activity_unit y u).1.lt_of_ne (Ne.symm hn)))
  exact hn (hd.negative (Nat.le_of_mul_le_mul_right (by omega) (length_pos nn))
    (Nat.le_of_lt_succ (lt_of_mul_lt_mul_right (hh.trans_le hb) (by omega))))

theorem locked (hd : Decision U w δ β₀ y T a b η m true)
    (hc : Cycle (C).layout w δ ε θ q₀ ((C).state Logic.Table.lit w β₀))
    (ht : (m+23+startBy δ)*L + 3*S ≤ t) (hu : t ≤ T) (hb : t ≤ (b+1)*L)
    (he : ∀ u, t ≤ u+2*S → u ≤ t → ‖e u‖ ≤ η) :
    ‖x t - orbit (C).layout w δ ε θ q₀ ((C).state Logic.Table.lit w β₀) t‖ ≤
      Signal.amplify h.path.built * η := by
  have hp : 0 < (m+23+startBy δ)*L := Nat.mul_pos (by omega) (length_pos _)
  apply h.tracking hd.course hd.single hc (by omega) hu ht hb he
  · intro j hj hu'
    have hl : 6001+wait δ ≤ j := by unfold startBy at hj;omega
    exact (hd.persists (by omega : 6000 ≤ j) hu').2.2.1 hl
  exact fun _ hj hu' => hd.final_copy (by omega) (by omega) hu'

theorem approach {rest : I → ℚ} (hh : Approach U w δ β₀ y T a b η m rest s τ)
    (hc : Cycle (C).layout w δ ε θ q₀ (U.periodRow rest (β₀/w)))
    (ht : (s+3)*L+3*S ≤ t) (hu : t ≤ T) (hb : t ≤ (m+1)*L)
    (he : ∀ u, t ≤ u+2*S → u ≤ t → ‖e u‖ ≤ 8*τ) :
    ‖x t - orbit (C).layout w δ ε θ q₀ (U.periodRow rest (β₀/w)) t‖ ≤
      Signal.amplify h.path.built * (8*τ) := by
  have hp : 0 < (s+3)*L := Nat.mul_pos (by omega) (length_pos _)
  apply h.tracking hh.course hh.single hc (by omega) hu ht hb he
  · intro j hj hu'
    have hl : 6001+wait δ ≤ j := by have := hh.relaxed.1;unfold startBy at *;omega
    exact hh.full hl hu'
  exact fun _ hj hu' => hh.intermediate hj hu'

end Physical

end Relay
end Calendar
end Competing
