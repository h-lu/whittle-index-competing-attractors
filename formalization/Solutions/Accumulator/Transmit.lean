module
public import Solutions.Accumulator.Interior

/-! The final difference integrates the preceding toggle. The toggle sees the previous first sum irrespective of the receiving copy. -/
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

def gval (U : Logic.Table I) (p : Fin U.circuit.n → ℝ) (d : Bool) :=
  delta (U.circuit.avg p) (toggle d)

theorem step.mean (h : step U p q z η) (hg : internal g) (hf : g ≠ fire)
    (hu : ∀ i, (C).group i = g → z i ∈ Set.Icc (0:ℝ) 1) :
    |(M) readings g - U.eqn ((M) p) ((M) q) 0 g| ≤ η := by
  let f := fun i => z i - (C).net p q i
  have he : (M) readings g = U.eqn ((M) p) ((M) q) 0 g + (M) f g := by
    apply Signal.average (show g ≠ (C).fire from hf) p f (r := ((C).intended g g:ℝ))
    intro i hi
    have ht := Signal.net (U := U) p q 0 hi
    rw [show g₂ 0 = 0 from read_zero (by norm_num),mul_zero,add_zero] at ht
    rw [comp_apply,read_of_mem (hu i hi),← ht]
    unfold f;ring
  have hh : Around U f g 0 η := fun i hi => by rw [sub_zero];exact h i (hi.symm ▸ hg)
  have hw := hh.mean
  rw [sub_zero] at hw
  rwa [he,add_sub_cancel_left]

theorem On.toggle_eq (h : On U p z η) (d c : Bool) :
    Around U readings (toggle d c) (Calendar.read ((M) p (work (U.P.out d))/4 -
      (M) p weight/8 + sgn c * Signal.u U d p/2)) η := by
  intro i hi
  have ht := h.drive.eqn hi (by simp [internal])
  rw [Logic.Table.eqn,guardAt,h.power.fed (by simp),h.silent.zero,add_sub_cancel_right,mul_zero,
    sub_zero,delta,feq _ (by simp [hi]),feq _ (by simp [hi]),feq _ (by simp [hi]),
    feq _ (by simp [hi])] at ht
  exact clip_error ht

theorem On.toggle_bound (h : On U p z η) (d : Bool) :
    |gval U readings d| ≤ |Signal.u U d p|+2*η := by
  let x := (M) p (work (U.P.out d))/4 - (M) p weight/8
  let y := Signal.u U d p
  have ht := (h.toggle_eq d true).mean
  have hf := (h.toggle_eq d false).mean
  have hh := read_lip (x+sgn true*y/2) (x+sgn false*y/2)
  rw [show x+sgn true*y/2-(x+sgn false*y/2) = y by norm_num [sgn,sign];ring] at hh
  unfold x y at hh
  rw [gval,delta,abs_le]
  constructor <;> linarith only [(abs_le.mp ht).1,(abs_le.mp ht).2,(abs_le.mp hf).1,
    (abs_le.mp hf).2,(abs_le.mp hh).1,(abs_le.mp hh).2]

namespace Prefix
variable (f : Prefix U w δ β y T a b η m)
include f

theorem final_step (hk : a+2 ≤ k) (hu : k < m) (hw : Margin η k) (d : Bool) :
    |(tₖ) (k+1) d - ((tₖ) k d + gval U ((A) k) d)| ≤ 2*η := by
  have hh (c : Bool) := (f.on (by omega : a < k) hu).drive.mean
    (by simp [internal] : internal (finalPair d c : Gate I)) (by simp) (by
      intro i hi
      have ht := f.interior hk hu hw (Or.inr hi)
      exact ⟨f.pos.le.trans ht.1,ht.2.trans (by linarith [f.pos])⟩)
  have ht := hh true
  have hf := hh false
  rw [Logic.Table.eqn,f.central (by omega) hu.le] at ht hf
  change |delta ((M) (Calendar.read ∘ (Zₗ) (k+1))) (finalPair d) -
    (delta ((M) ((A) k)) (finalPair d) + delta ((M) ((A) k)) (toggle d))| ≤ _
  norm_num [sgn,sign,delta] at ht hf ⊢
  rw [abs_le]
  constructor <;> linarith only [(abs_le.mp ht).1,(abs_le.mp ht).2,(abs_le.mp hf).1,(abs_le.mp hf).2]

end Prefix

end Relay
end Calendar
end Competing
