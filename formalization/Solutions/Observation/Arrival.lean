module
public import Solutions.Observation.Start

/-! Transport the endpoint to residue zero while all circuit parameters remain abstract. This keeps kernel reduction independent of the compiled program dimension. -/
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

variable {c : Bool} {u₁ : ℝ}
local notation "ρ₀" => ((ε:ℝ)*w)⁻¹
local notation "K" => settledFrom δ r
local notation "W" => fun j d => ((ε:ℝ)*w)⁻¹ * Signal.running B ε θ U.coeff d e (j+1)
local notation "R" => (U.R:ℝ)
local notation "uₖ" => fun k d => Signal.u U d ((A) k)
local notation "tₖ" => fun k d => tval U ((A) k) d


def goal (U : Logic.Table I) (w δ ε : ℚ) (θ : Trim U.circuit.n) (q : ℝ) (d : Bool) :=
  let A₀ := (U.circuit.layout.board w δ).apparatus ε θ
  if d then orbit U.circuit.layout w δ ε θ q (U.circuit.state Logic.Table.lit w (A₀.β q)) 0
  else A₀.π

theorem Physical.arrive (h : Physical U w δ ε θ q₀ y x e)
    (hd : Decision U w δ β₀ y ((b+1)*L) a b η m d)
    (hc : Cycle (C).layout w δ ε θ q₀ ((C).state Logic.Table.lit w β₀))
    (ht : m+2*wait δ+startBy δ+6097 ≤ b)
    (hv : ∀ u, u ≤ (b+1)*L → ‖e u‖ ≤ η) :
    ‖x (b*L) - goal U w δ ε θ q₀ d‖ ≤ Signal.amplify h.path.built * η := by
  have hu : b*L ≤ (b+1)*L := Nat.mul_le_mul_right _ (Nat.le_succ _)
  have hh : ∀ i, b*L ≤ i+2*S → i ≤ b*L → ‖e i‖ ≤ η :=
    fun i _ hi => hv i (hi.trans hu)
  cases d with
  | false =>
    simp only [goal,Bool.false_eq_true,ite_false]
    exact h.off hd (by rw [span,← mul_assoc,← add_mul];exact Nat.mul_le_mul_right _ (by omega)) hu hu hh
  | true =>
    have hw := h.locked hd hc (by
      rw [span,← mul_assoc,← add_mul];exact Nat.mul_le_mul_right _ (by omega)) hu hu hh
    rw [hc.periodic (mod_period ..)] at hw
    simp only [goal,ite_true]
    exact hw

end Relay
end Calendar
end Competing
