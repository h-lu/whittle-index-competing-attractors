module
public import Solutions.Signal.Clip
public import Solutions.Coupling.Launch

/-! Translate the comparison origin to period zero. The course records only background bounds, gate support and the local noisy delay estimate. -/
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

def atTime {X : Type} (f : ℕ → X) (a t : ℕ) := f (a+t)

theorem back_at (ht : span n ≤ t) (k : Step n) :
    a+back t k = back (a+t) k := by
  have hh := back_bounds t k ht
  unfold back at *;omega

theorem active_at (y : ℕ → ℝ) (a : ℕ) :
    Signal.activity (atTime y a) = atTime (Signal.activity y) a := rfl

theorem residual_at {B' : Board n} (ht : span n ≤ t) (a : ℕ) :
    B'.residual β (Signal.activity (atTime y a)) (atTime y a) t =
      B'.residual β (Signal.activity y) y (a+t) := by
  simp only [Board.residual,Board.base,Board.loss,Board.passive,mean,active_at,atTime,back_at ht]

theorem shifted (ht : span n ≤ t) {B' : Board n} {ε : ℚ} {θ : Trim n} {q : ℝ}
    {x e : ℕ → Space n} {d : ℕ → ℝ}
    (h : Signal.Path B' ε θ q x e) (hh : span n < t) (hc : Signal.Local e d η t)
    (hy : atTime y a = (B'.apparatus ε θ).y q ∘ x) :
    |B'.residual ((B'.apparatus ε θ).β q) (Signal.activity y) y (a+t) - d t/ε| ≤
      Signal.allowance B' ε θ * η := by
  rw [← residual_at ht,hy]
  exact h.residual hh hc

structure Course (U : Logic.Table I) (w δ : ℚ) (β : ℝ) (y : ℕ → ℝ) (T : ℕ) : Prop where
  win : U.Window w δ β (Signal.activity y) y (span U.circuit.n+1) T
  rate : (δ:ℝ) ≤ w/20
  quota : |β| ≤ (δ:ℝ)/20
  small : (w:ℝ) ≤ 1/10000
  height : ∀ i, 82/10 ≤ ((U.circuit.layout.board w δ).start i:ℝ)
  ordinary : ∀ t, span U.circuit.n < t → t ≤ T →
    Ordinary (U.circuit.layout.board w δ) β (Signal.activity y) y t
  support : ∀ t, t ≤ T → 0 < Signal.activity y t → t ≡ 0 [MOD half U.circuit.n]
  high : ∀ t, span U.circuit.n ≤ t → t ≤ T → 81/10 ≤ y t →
    ∃ k : Step U.circuit.n, ∃ i : Fin U.circuit.n, residue k = slot i.succ ∧
      14/100 < Signal.activity y (back t k)
  near : ∀ t u, t ≤ T → u ≤ T → t ≤ u+2*span U.circuit.n → u ≤ t+2*span U.circuit.n →
    t ≡ u [MOD period U.circuit.n] → 1/10 ≤ Signal.activity y u →
      |Signal.activity y t - Signal.activity y u| ≤ 1/50000000

def Single (n : ℕ) (y : ℕ → ℝ) (T : ℕ) :=
  ∀ t, t ≤ T → 0 < Signal.activity y t → t ≡ 0 [MOD period n]

namespace Course
variable (h : Course U w δ β y T)
include h

theorem width : 0 < (w:ℝ) := h.win.pos
theorem positive : 0 < D := h.win.valid.delta.1
theorem absolute (ht : S < t) (hu : t ≤ T) :
    |(B).residual β v y t| ≤ D/40 := h.ordinary t ht hu

theorem shift (ha : a ≡ 0 [MOD H]) (hu : a+b ≤ T) :
    Course U w δ β (atTime y a) b := by
  refine ⟨⟨h.win.gains,h.win.safe,h.win.valid,h.win.width,?_⟩,h.rate,h.quota,h.small,
    h.height,?_,?_,?_,?_⟩
  · intro t ht hb
    rw [residual_at (by omega)]
    exact h.win.noise _ (by omega) (by omega)
  · intro t ht hb
    change |(B).residual β (Signal.activity (atTime y a)) (atTime y a) t| ≤ D/40
    rw [residual_at (by omega)]
    exact h.absolute (by omega) (by omega)
  · intro t ht hv
    exact ha.add_left_cancel (by rw [zero_add];exact h.support (a+t) (by omega) hv)
  · intro t ht hb hy
    obtain ⟨k,i,hk,hv⟩ := h.high (a+t) (by omega) (by omega) hy
    rw [← back_at ht] at hv
    exact ⟨k,i,hk,hv⟩
  intro t u ht hb hh hk he hv
  exact h.near (a+t) (a+u) (by omega) (by omega) (by omega) (by omega) (he.add_left a) hv
end Course

end Relay
end Calendar
end Competing
