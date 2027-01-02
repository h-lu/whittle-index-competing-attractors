module
public import Solutions.Relay.Compare
public import Solutions.Relay.Weight
public import Solutions.Relay.Clock

/-! Latch bounds with the exact four-period delay. Only the upper bound survives suppression and missing readiness. -/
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

local notation "M" => Circuit.avg C
local notation "X" => fun j : ℕ => rows G (j*L-H)
local notation "P" => fun j : ℕ => Circuit.avg C ((A) j) power

variable {m : ℕ} {d c : Bool} {e x : ℝ}
local notation "atG" => fun (j : ℕ) (d : Gate I) => Circuit.avg C ((A) j) d

local notation "readings" => Calendar.read ∘ z
local notation "R" => (U.R:ℝ)
local notation "J" => (U.S:ℝ)

def Feedback (U : Logic.Table I) (p z : Fin U.circuit.n → ℝ) (d : Bool) (x η : ℝ) :=
  ∀ i, U.circuit.group i = latch d →
    |z i - ((U.S:ℝ)*U.inputRow p i (latch d) + x)| ≤ 21*η

def Ceiling (U : Logic.Table I) (p z : Fin U.circuit.n → ℝ) (d : Bool) (x η : ℝ) :=
  ∀ i, U.circuit.group i = latch d →
    z i ≤ (U.S:ℝ)*U.inputRow p i (latch d) + x + 21*η

theorem Feedback.upper (h : Feedback U p z d x η) : Ceiling U p z d x η :=
  fun i hi => by linarith [(abs_le.mp (h i hi)).2]

namespace step
variable (h : step U p q z η)
include h

theorem latch_eq (hi : (C).group i = latch d) :
    |z i - (J*U.inputRow p i (latch d) +
      (sgn d*delta ((M) p) carry-2*(M) p (offsetGate d)) +
      10*((M) p (ready 19)-1) - (if d then 0 else 2*J*(M) p mute))| ≤ η := by
  have ht := h.eqn hi (by simp [internal])
  rwa [Logic.Table.eqn,delta,feq _ (g := carry true) (by simp [hi]),
    feq _ (g := carry false) (by simp [hi]),feq _ (g := offsetGate d) (by simp [hi]),
    feq _ (g := ready 19) (by simp [hi]),feq _ (g := mute) (by simp [hi])] at ht

theorem ceiling (hg : U.Gains) (hp : U.Legal p)
    (hx : |sgn d*delta ((M) p) carry - 2*(M) p (offsetGate d) - x| ≤ 20*η) :
    Ceiling U p z d x η := by
  intro i hi
  have hh : (0:ℝ) ≤ if d then 0 else 2*J*(M) p mute := by
    split
    · exact le_rfl
    exact mul_nonneg (by linarith [hg.lock]) (Logic.Table.mean_unit hp mute).1
  linarith only [(abs_le.mp (h.latch_eq hi)).2,(abs_le.mp hx).2,hh,
    (Logic.Table.mean_unit hp (ready 19)).2]

theorem feedback (ha : Group U p (ready 19) 1) (hb : Group U p mute 0)
    (hx : |sgn d*delta ((M) p) carry - 2*(M) p (offsetGate d) - x| ≤ 20*η) :
    Feedback U p z d x η := by
  intro i hi
  have hh := h.latch_eq hi
  rw [ha.avg,hb.avg,mul_zero,ite_self] at hh
  rw [abs_le]
  constructor <;> linarith only [(abs_le.mp hh).1,(abs_le.mp hh).2,(abs_le.mp hx).1,(abs_le.mp hx).2]

end step

namespace Prefix
variable (f : Prefix U w δ β y T a b η m)
include f

theorem compare (hk : a < k) (hu : k+2 ≤ m)
    (ht : step U ((A) (k+2)) 0 ((Zₗ) (k+3)) η) (d : Bool) :
    |sgn d*delta ((M) ((A) (k+3))) carry - 2*(M) ((A) (k+3)) (offsetGate d) -
      request U ((A) k) d| ≤ 20*η := by
  have hh := f.early
  have hw : On U ((A) (k+2)) ((Zₗ) (k+3)) η :=
    ⟨legal _,ht,f.power_on (by omega) hu,(f.unmuted (by omega) hu).silent⟩
  exact (f.on hk (by omega)).compare (f.on (by omega : a < k+1) hu) hw d

theorem ceiling (hk : a < k) (hu : k+2 ≤ m)
    (ht : step U ((A) (k+2)) 0 ((Zₗ) (k+3)) η)
    (ht' : step U ((A) (k+3)) 0 ((Zₗ) (k+4)) η) (d : Bool) :
    Ceiling U ((A) (k+3)) ((Zₗ) (k+4)) d (request U ((A) k) d) η :=
  ht'.ceiling f.gains (legal _) (f.compare hk hu ht d)

theorem feedback (hk : a+18 ≤ k) (hu : k+4 ≤ m) (d : Bool) :
    Feedback U ((A) (k+3)) ((Zₗ) (k+4)) d (request U ((A) k) d) η := by
  have he := f.early
  exact (f.run (by omega : 6000 ≤ k+3) hu).feedback
    (f.ready_on 19 (by change a+19+2 ≤ k+3;omega) (by omega))
    (f.unmuted (by omega) (by omega)).silent (f.compare (by omega) (by omega)
      (f.run (by omega) (by omega)) d)

end Prefix

end Relay
end Calendar
end Competing
