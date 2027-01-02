module
public import Solutions.Accumulator.Twins

/-! Accumulate deterministic errors first. This proves interiority before appealing to cancellation of centered innovations. -/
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

variable {g' : Bool → Gate I}
local notation "uₖ" => fun k d => Signal.u U d ((A) k)
local notation "tₖ" => fun k d => tval U ((A) k) d

def Margin (η : ℝ) (k : ℕ) := 100*((k:ℝ)+1)^2 * η ≤ decay k

theorem Margin.earlier (h : Margin η k) (he : 0 ≤ η) (hl : l ≤ k) : Margin η l := by
  apply le_trans _ (h.trans (decay_anti hl))
  gcongr

theorem Margin.small (h : Margin η k) (he : 0 ≤ η) : 100*η ≤ decay k := by
  have hh : 100 ≤ 100*((k:ℝ)+1)^2 := by nlinarith [Nat.cast_nonneg (α := ℝ) k]
  exact (mul_le_mul_of_nonneg_right hh he).trans h

theorem Margin.mid (h : Margin η k) (he : 0 ≤ η) (hw : decay k - 2*η ≤ x) (hu : x ≤ 1)
    {z : ℝ} (hz : |z-x/4| ≤ ((k:ℝ)+1)^2*η) :
    η ≤ z ∧ z ≤ 1-2*η := by
  unfold Margin at h
  constructor <;> linarith only [(abs_le.mp hz).1,(abs_le.mp hz).2,h,hw,hu,decay_le k,Margin.small h he]

namespace Prefix
variable (f : Prefix U w δ β y T a b η m)
include f

theorem twins (hk : 6000 ≤ k) (hu : k ≤ m) (d : Bool) :
    Twin U ((A) k) (first d) (k*η) ∧ Twin U ((A) k) (toggle d) (k*η) ∧
      Twin U ((A) k) (finalPair d) ((k:ℝ)^2*η) := by
  have he := f.pos
  induction k,hk using Nat.le_induction with
  | base =>
    exact ⟨Twin.initial f.began (by simp) (by positivity),Twin.initial f.began (by simp) (by positivity),
      Twin.initial f.began (by simp) (by positivity)⟩
  | succ k hk ih =>
    have ht := f.run hk hu
    obtain ⟨h₁,h₂,h₃⟩ := ih (by omega)
    push_cast
    rw [add_mul (k:ℝ) 1 η,one_mul]
    refine ⟨twin_clip (z := (Zₗ) (k+1)) fun c => ht.twin_first d c h₁,twin_clip (z := (Zₗ) (k+1)) fun c => ht.twin_toggle d c h₁,
      twin_clip (z := (Zₗ) (k+1)) fun c => (ht.twin_final d c h₃ h₂).mono ?_⟩
    linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) he.le]

theorem central (hk : a < k) (hu : k ≤ m) (x : ℝ) : guardAt ((M) ((A) k)) x = x := by
  have ha := f.early
  rw [guardAt,(f.power_on hk hu).avg,(f.unmuted (by omega) hu).silent.avg];ring

theorem interior (hk : a+2 ≤ k) (hu : k < m) (hw : Margin η k)
    (hi : (C).group i = first d c ∨ (C).group i = finalPair d c) :
    η ≤ (Zₗ) (k+1) i ∧ (Zₗ) (k+1) i ≤ 1-2*η := by
  have ha := f.early
  have he := f.pos
  have ht := f.run (by omega : 6000 ≤ k) hu
  obtain ⟨h₁,h₂,h₃⟩ := f.twins (by omega : 6000 ≤ k) hu.le d
  apply hw.mid he.le (f.weight_lower hk hu.le).mean (Logic.Table.mean_unit (legal _) weight).2
  rw [← f.central (by omega : a < k) hu.le ((M) ((A) k) weight/4)]
  have hp := mul_nonneg (Nat.cast_nonneg (α := ℝ) k) he.le
  rcases hi with hi|hi
  · exact (ht.twin_first d c h₁ i hi).trans (by linarith [mul_nonneg (sq_nonneg (k:ℝ)) he.le])
  exact (ht.twin_final d c h₃ h₂ i hi).trans (by linarith)

end Prefix

end Relay
end Calendar
end Competing
