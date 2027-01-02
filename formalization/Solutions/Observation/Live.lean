module
public import Solutions.Observation.Full
public import Solutions.Signal.Prefix

/-! The empirical copies satisfy the actual bank increment on every sufficiently late live date. Off-slot components are excluded using the measured widths. -/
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

def settledFrom (δ : ℚ) (cycles : ℕ) := startBy δ + 2001 + settledBy δ cycles

theorem settled_after (δ : ℚ) (r : ℕ) : startBy δ + 2001 ≤ settledFrom δ r :=
  Nat.le_add_right ..

theorem settled_program (δ : ℚ) (r : ℕ) : settledBy δ r ≤ settledFrom δ r :=
  Nat.le_add_left ..

namespace Measured
variable (h : Measured U w δ ε θ q₀ y x e T η)
    (f : Prefix U w δ (((U.circuit.layout.board w δ).apparatus ε θ).β q₀) y T a b η m)
include h f

theorem routed (hk : settledFrom δ r ≤ k) (hu : k ≤ m) (i : Fin nn) :
    Signal.Ready B ε θ q₀ x (k*L+slot i.succ) i := by
  have he := settled_after δ r
  have hh : 6000 ≤ k := by have := f.early;have := f.late;omega
  have hv : startBy δ * L + S ≤ k*L := by
    rw [span,← add_mul];exact Nat.mul_le_mul_right _ (by omega)
  have ht : 2*S ≤ k*L := length_of (by omega)
  have hb := prior_bound (hu.trans f.within) f.horizon
  have hl := slot_lt i.succ
  have hp := span_pos nn
  have hr : k*L+slot i.succ < (m+1)*L := by
    rw [Nat.succ_mul]
    have := Nat.mul_le_mul_right (period nn) hu
    have := period_lt i.succ
    omega
  refine ⟨by omega,by simp [Nat.mod_eq_of_lt (period_lt i.succ)],?_,?_⟩
  · intro l
    have := back_bounds (k*L+slot i.succ) l (by omega)
    exact h.full f (by omega) (by omega) (by omega)
  intro l j hj
  apply (f.course.direct ht hb (mod_pair _ _) i).2
  by_contra! hn
  have := back_bounds (k*L+slot i.succ) l (by omega)
  exact hj (h.excluded f (by omega) (by omega) hn j)

theorem live (hk : settledFrom δ r ≤ k) (hu : k < m) (hw : Margin η k) (d : Bool) :
    Signal.Live U w δ ε θ q₀ x (k+1) d := by
  intro c i hi
  have hh := settled_after δ r
  have ha := f.late
  have he := f.early
  have ht := prior_bound (show k+1 ≤ b from hu.trans_le f.within) f.horizon
  have hp := slot_lt i.succ
  have hl := length_pos nn
  have hv : 0 < (k+1)*L := Nat.mul_pos (Nat.succ_pos _) hl
  obtain ⟨h₁,h₂⟩ := f.interior (by omega : a+2 ≤ k) hu hw (Or.inl hi)
  refine ⟨h.routed f (by omega : settledFrom δ r ≤ k+1) hu i,?_⟩
  apply (h.tight ((k+1)*L+slot i.succ) (by omega) (by omega) i).interior
  · rw [h.observed];exact h₁
  rw [h.observed];exact h₂

theorem nominal (hk : 0 < k) (hu : k ≤ m) (d : Bool) :
    |Signal.u U d ((Aₜ) k)-Signal.u U d ((A) k)| ≤ 2*η := by
  have ht := prior_bound (hu.trans f.within) f.horizon
  have hv := Nat.mul_pos hk (length_pos nn)
  let err := fun i => (Aₜ) k i-(A) k i
  have hw (i) : |err i| ≤ η := by
    have hp := slot_lt i.succ
    have hh := (h.tight (k*L+slot i.succ) (by omega) (by omega) i).reading
    rw [h.observed] at hh
    exact hh
  have hl (c) : |(Circuit.avg C) ((Aₜ) k) (first d c) - (Circuit.avg C) ((A) k) (first d c)| ≤ η := by
    rw [Circuit.avg,Circuit.avg,← sub_div,← sum_sub_distrib]
    change |(Circuit.avg C) err (first d c)| ≤ η
    simpa using (show Around U err (first d c) 0 η from fun i _ => by simpa using hw i).mean
  rw [Signal.u,Signal.u,delta,delta,abs_le]
  constructor <;> linarith only [(abs_le.mp (hl true)).1,(abs_le.mp (hl true)).2,
    (abs_le.mp (hl false)).1,(abs_le.mp (hl false)).2]

end Measured

end Relay
end Calendar
end Competing
