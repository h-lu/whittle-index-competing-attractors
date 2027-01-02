module
public import Solutions.Relay.Closed

/-! One-step inequalities for the minimum and maximum latch copies. The receiver is omitted in the feedback average. -/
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

theorem Ceiling.bound {r : ℝ} (h : Ceiling U p z d x η) (hg : U.Gains) (hp : U.Legal p)
    (hl : Below U p (latch d) r) (hx : J*r + x+21*η ≤ e) (he : 0 ≤ e) :
    Below U readings (latch d) e := by
  intro i hi
  apply high_read he
  exact (h i hi).trans ((add_le_add_left (add_le_add_left
    (mul_le_mul_of_nonneg_left (hl.send hp (by simp) i) (by linarith [hg.lock] : 0 ≤ J)) _) _).trans hx)

def ceilingVal (g e : ℝ) (k : ℕ) := e*g^k - e

theorem Ceiling.grow (h : Ceiling U p z d x η) (hg : U.Gains) (hp : U.Legal p)
    (hl : Below U p (latch d) (ceilingVal J e k)) (hx : x+21*η ≤ e) (he : 0 ≤ e) :
    Below U readings (latch d) (ceilingVal J e (k+1)) := by
  have hj := hg.lock
  apply h.bound hg hp hl
  · unfold ceilingVal;rw [pow_succ]
    linarith only [he,hx,mul_le_mul_of_nonneg_right hj he]
  exact sub_nonneg.mpr (le_mul_of_one_le_right he (one_le_pow₀ (by linarith)))

theorem Feedback.bound {r : ℝ} (h : Feedback U p z d x η) (hg : U.Gains) (hp : U.Legal p)
    (hl : Above U p (latch d) (min 1 r))
    (hx : e ≤ J*r+x-21*η) (hc : 1 ≤ J+x-21*η) :
    Above U readings (latch d) (min 1 e) := by
  intro i hi
  apply low_read (min_le_left ..)
  have ht := hl.send hp (by simp) i
  have hh := (abs_le.mp (h i hi)).1
  have hm := mul_le_mul_of_nonneg_left ht (by linarith [hg.lock] : 0 ≤ J)
  rw [min_le_iff]
  rcases le_total 1 r with hh'|hh'
  · rw [min_eq_left hh'] at hm;left;linarith
  rw [min_eq_right hh'] at hm;right;linarith

theorem Feedback.raise (h : Feedback U p z d x η) (hg : U.Gains) (hp : U.Legal p)
    (hl : Above U p (latch d) (min 1 (e*J^k))) (hx : e ≤ x-21*η) (he : 0 ≤ e) :
    Above U readings (latch d) (min 1 (e*J^(k+1))) := by
  apply h.bound hg hp hl
  · rw [pow_succ];linarith
  linarith [hg.lock]

def floorVal (g e : ℝ) (k : ℕ) := min 1 (e*g^4*g^k + e)

theorem Feedback.grow (h : Feedback U p z d x η) (hg : U.Gains) (hp : U.Legal p)
    (hl : Above U p (latch d) (floorVal J e k)) (hx : -e ≤ x-21*η) (he : 0 ≤ e) (hs : e ≤ 1) :
    Above U readings (latch d) (floorVal J e (k+1)) := by
  apply h.bound hg hp (r := e*J^4*J^k+e) hl
  · rw [pow_succ _ k]
    linarith only [hx,he,mul_le_mul_of_nonneg_right hg.lock he]
  linarith [hg.lock]

theorem ratio {g : ℝ} (hg : 512 ≤ g) (he : 0 ≤ e) (ht : floorVal g e k ≤ 1/20) :
    ceilingVal g e (k+3) ≤ 1/20 := by
  have hv := (min_le_iff.mp ht).resolve_left (by norm_num)
  unfold ceilingVal
  rw [pow_add]
  have hh := mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by linarith : 1 ≤ g) (by decide : 3 ≤ 4))
    (mul_nonneg he (pow_nonneg (by linarith : 0 ≤ g) k))
  linarith

end Relay
end Calendar
end Competing
