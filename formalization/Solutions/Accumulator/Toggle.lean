module
public import Solutions.Accumulator.Transmit

/-! High and low program outputs respectively transmit and block the first signed difference, with a uniform additive tolerance. -/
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

namespace On
variable (h : On U p z η)
include h

theorem transmit (hh : (M) p weight ≤ (M) p (work (U.P.out d))) (hu : 4*|Signal.u U d p| ≤ (M) p weight) :
    |gval U readings d - Signal.u U d p| ≤ 2*η := by
  have hv (c : Bool) := h.toggle_eq d c
  have hw := (Logic.Table.mean_unit h.legal (work (U.P.out d))).2
  have hg (c : Bool) := (hv c).mean
  have hh' (c : Bool) : (M) p (work (U.P.out d))/4 -
      (M) p weight/8 + sgn c * Signal.u U d p/2 ∈ Set.Icc (0:ℝ) 1 := by
    have hp := abs_le.mp (sign_bound c (le_refl |Signal.u U d p|))
    constructor <;> linarith [hp.1,hp.2]
  have ht := hg true
  have hf := hg false
  rw [read_of_mem (hh' _)] at ht hf
  norm_num [sgn,sign] at ht hf
  rw [gval,delta,abs_le]
  constructor <;> linarith only [(abs_le.mp ht).1,(abs_le.mp ht).2,(abs_le.mp hf).1,(abs_le.mp hf).2]

theorem block (hh : 2*(M) p (work (U.P.out d)) + 4*|Signal.u U d p| ≤ (M) p weight) :
    |gval U readings d| ≤ 2*η := by
  have hc (c : Bool) : |(M) readings (toggle d c)-0| ≤ η := by
    have ht := (h.toggle_eq d c).mean
    rwa [read_zero (by linarith [(abs_le.mp (sign_bound c (le_refl |Signal.u U d p|))).2] :
      (M) p (work (U.P.out d))/4 - (M) p weight/8 + sgn c * Signal.u U d p/2 ≤ 0)] at ht
  rw [gval,delta,abs_le]
  constructor <;> linarith only [(abs_le.mp (hc true)).1,(abs_le.mp (hc true)).2,
    (abs_le.mp (hc false)).1,(abs_le.mp (hc false)).2]

end On

namespace Prefix
variable (f : Prefix U w δ β y T a b η m)
include f

theorem output (hk : a+5 ≤ k) (hu : k < m) (hm : Margin η k)
    (hh : 2*factor δ * decay k ≤ (M) ((A) k) (work (U.P.out d)))
    (hl : (M) ((A) k) (work (U.P.out (!d))) ≤ decay k/8) :
    |gval U ((A) (k+1)) d - (uₖ) k d| ≤ 2*η ∧ |gval U ((A) (k+1)) (!d)| ≤ 2*η := by
  have he := f.early
  have hf := f.on (by omega : a < k) hu
  have hh' := (f.weight_lower (by omega : a+2 ≤ k) hu.le).mean
  have hv := hm.small f.pos.le
  have hw (c : Bool) : 4*|Signal.u U c ((A) k)| ≤ decay k/4 := by
    have ht : |Signal.u U c ((A) k)| ≤ 2*(k*η) :=
      (f.twins (by omega : 6000 ≤ k) hu.le c).1.mean
    unfold Margin at hm
    linarith [mul_nonneg (sq_nonneg ((k:ℝ)-1)) f.pos.le,f.pos]
  constructor
  · apply hf.transmit
    · apply (f.weight_upper hk hu.le).mean.trans
      have hr : 1 ≤ factor δ := one_le_pow₀ (by norm_num)
      linarith [le_mul_of_one_le_left (decay_pos k).le hr,f.pos]
    linarith [hw d,f.pos]
  apply hf.block
  linarith [hw (!d),f.pos]

end Prefix

end Relay
end Calendar
end Competing
