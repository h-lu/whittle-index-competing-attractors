module
public import Solutions.Relay.Precise

/-! Marker inequalities on the period grid. The predecessor set consists of exactly the previous thousand copies of the same residue. -/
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

theorem origin {n u} (h : u ≡ 0 [MOD period n]) :
    ∃ j, u = j*period n := by
  obtain ⟨j,hj⟩ := Nat.modEq_zero_iff_dvd.mp h
  exact ⟨j,hj.trans (mul_comm ..)⟩

theorem earlier {n} (hp : Parent n (k*period n) t) :
    ∃ j, j < k ∧ k ≤ j+1000 ∧ t = j*period n := by
  obtain ⟨j,rfl⟩ := origin (hp.same.trans (mod_period _ _))
  refine ⟨j,lt_of_mul_lt_mul_right hp.lt (by omega),?_,rfl⟩
  apply Nat.le_of_mul_le_mul_right _ (length_pos n)
  rw [add_mul]
  exact hp.near

theorem heated {n} (hy : ∀ l, l ≤ k → k ≤ l+2000 → Signal.activity y (l*period n) = 1) :
    Bright n y (k*period n) := by
  intro t ht hu he
  obtain ⟨l,rfl⟩ := origin (he.trans (mod_period _ _))
  refine hy l (Nat.le_of_mul_le_mul_right (prior he hu) (length_pos n)) ?_
  apply Nat.le_of_mul_le_mul_right _ (length_pos n)
  rw [add_mul];exact ht

def hist (z : ℕ → ℝ) (k : ℕ) (p : ℝ → Prop) :=
  ∀ j, j < k → k ≤ j+1000 → p (z j)

theorem lower {n} {x : ℝ} (hk : 4000 ≤ k)
    (hh : hist (fun j => Signal.activity y (j*period n)) k (x ≤ ·)) :
    x ≤ mean n (Signal.activity y) (k*period n) := by
  apply le_mean (le_trans (by omega) (length_of hk))
  intro t ht
  obtain ⟨j,hj,hu,rfl⟩ := earlier ht
  exact hh j hj hu

theorem upper {n} {x : ℝ} (hk : 4000 ≤ k)
    (hh : hist (fun j => Signal.activity y (j*period n)) k (· ≤ x)) :
    mean n (Signal.activity y) (k*period n) ≤ x := by
  apply mean_le (le_trans (by omega) (length_of hk))
  intro t ht
  obtain ⟨j,hj,hu,rfl⟩ := earlier ht
  exact hh j hj hu

theorem activity_unit (y : ℕ → ℝ) (t) :
    Signal.activity y t ∈ Set.Icc (0:ℝ) 1 := read_le _

theorem activated {x : ℝ} (hh : 0 < Signal.activity y t) (hu : -y t ≤ x) :
    Signal.activity y t ≤ x := by
  have he := lt_of_lt_of_le hh (min_le_right 1 _ : Signal.activity y t ≤ max (-y t) 0)
  exact le_trans (min_le_right ..) (max_le hu (((lt_max_iff.mp he).resolve_right (lt_irrefl _)).le.trans hu))

namespace Course
variable (h : Course U w δ β y T)
include h

theorem bounds (hk : 4000 ≤ k) (hb : k*L ≤ T) :
    |y (k*L) - (D - β - (1+2*D)*mean nn v (k*L) +
      (w:ℝ)/4 * (A) (k-1) (C).output)| ≤ D/40 := by
  have hh : S < k*L := by have := length_of (n := nn) hk;have := span_pos nn;omega
  have he := h.marker (length_of hk) hb (mod_pair _ _)
  rw [show k*L - L = (k-1)*L by rw [Nat.sub_mul,one_mul]] at he
  dsimp only
  rw [he,add_sub_cancel_left]
  exact h.absolute hh hb

theorem ascend (hk : 4000 ≤ k) (hb : k*L ≤ T)
    (hf : (A) (k-1) (C).output = 0) {x : ℝ} (hx : 3/5 ≤ x)
    (hh : hist (ℳ) k (x ≤ ·)) :
    x+D/10 ≤ -y (k*L) := by
  have hu := (abs_le.mp (h.bounds hk hb)).2
  dsimp only at hf hu
  rw [hf,mul_zero,add_zero] at hu
  have hl : x ≤ mean nn v (k*L) := lower hk hh
  linarith [h.positive,(abs_le.mp h.quota).1,
    mul_le_mul_of_nonneg_left (hx.trans hl) h.positive.le]

theorem fall (hk : 4000 ≤ k) (hb : k*L ≤ T)
    (hf : (A) (k-1) (C).output = 1) {x : ℝ} (hx : x ≤ 1)
    (hh : hist (ℳ) k (· ≤ x)) :
    -y (k*L) + D/10 ≤ x := by
  have hu := (abs_le.mp (h.bounds hk hb)).1
  dsimp only at hf hu
  rw [hf,mul_one] at hu
  have hl : mean nn v (k*L) ≤ x := upper hk hh
  linarith [h.positive,h.rate,(abs_le.mp h.quota).2,
    mul_le_of_le_one_right h.positive.le (hl.trans hx)]

theorem retreat (hk : 4000 ≤ k) (hb : k*L ≤ T) {x : ℝ} (hx : x ≤ 4/10)
    (hh : hist (ℳ) k (· ≤ x)) :
    -y (k*L) + D/10 ≤ x := by
  have hu := (abs_le.mp (h.bounds hk hb)).1
  have hf : 0 ≤ (A) (k-1) (C).output := (read_le _).1
  have hl : mean nn v (k*L) ≤ x := upper hk hh
  linarith [h.positive,(abs_le.mp h.quota).2,
    mul_nonneg h.width.le hf,mul_le_mul_of_nonneg_left (hl.trans hx) h.positive.le]

end Course

end Relay
end Calendar
end Competing
