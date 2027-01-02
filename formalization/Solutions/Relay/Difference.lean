module
public import Solutions.Relay.Estimates

/-! Three feed-forward layers of the signed comparison, with explicit errors from clipping. First obtain copywise estimates for each link. -/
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

def tval (U : Logic.Table I) (p : Fin U.circuit.n → ℝ) (d : Bool) :=
  delta (U.circuit.avg p) (finalPair d)

def difference (U : Logic.Table I) (p : Fin U.circuit.n → ℝ) :=
  |tval U p true|-|tval U p false|

def balance (U : Logic.Table I) (p : Fin U.circuit.n → ℝ) :=
  U.circuit.avg p clock - U.circuit.avg p weight

def request (U : Logic.Table I) (p : Fin U.circuit.n → ℝ) (d : Bool) :=
  min (balance U p) (sgn d * difference U p)

theorem tval_bound (hp : U.Legal p) (d : Bool) : |tval U p d| ≤ 1 := by
  unfold tval delta
  have ht := Logic.Table.mean_unit hp (finalPair d true)
  have hf := Logic.Table.mean_unit hp (finalPair d false)
  rw [abs_le];constructor <;> linarith [ht.1,ht.2,hf.1,hf.2]

theorem both_parts (hx : |x| ≤ 1) :
    Calendar.read (sgn true*x) + Calendar.read (sgn false*x) = |x| := by
  rcases le_total 0 x with h|h
  · have hh : x ∈ Set.Icc (0:ℝ) 1 := ⟨h,(abs_le.mp hx).2⟩
    norm_num [sgn,sign,abs_of_nonneg h,read_of_mem hh,read_zero (neg_nonpos.mpr h)]
  have hh : -x ∈ Set.Icc (0:ℝ) 1 := ⟨neg_nonneg.mpr h,by linarith [(abs_le.mp hx).1]⟩
  norm_num [sgn,sign,abs_of_nonpos h,read_of_mem hh,read_zero h]

theorem recenter {x' : ℝ} (h : Around U p g (Calendar.read x') η)
    (hu : x ∈ Set.Icc (0:ℝ) 1) (he : |x'-x| ≤ e) : Around U p g x (η+e) := by
  intro i hi
  have hl := clip_error he
  rw [read_of_mem hu] at hl
  exact (abs_sub_le ..).trans (add_le_add (h i hi) hl)

structure On (U : Logic.Table I) (p z : Fin U.circuit.n → ℝ) (η : ℝ) : Prop where
  legal : U.Legal p
  drive : step U p 0 z η
  power : Group U p Gate.power 1
  silent : Group U p mute 0

theorem Prefix.on (f : Prefix U w δ β y T a b η m) (hk : a < k) (hu : k < m) :
    On U ((A) k) ((Zₗ) (k+1)) η := by
  have hh := f.early
  exact ⟨legal _,f.run (by omega) hu,f.power_on hk hu.le,(f.unmuted (by omega) hu.le).silent⟩

namespace On
variable (h : On U p z η)
include h

theorem sample (hg : internal g) (he : ∀ i, (C).group i = g →
    U.eqn (U.inputRow p i) (U.inputRow 0 i) 0 g = guardAt (U.inputRow p i) x) :
    Around U readings g (Calendar.read x) η := by
  intro i hi
  have ht := h.drive.eqn hi hg
  rw [he i hi,guardAt,h.power.fed (by simp),h.silent.zero,add_sub_cancel_right,mul_zero,sub_zero] at ht
  exact clip_error ht

theorem parts (d c : Bool) :
    Around U readings (part d c) (Calendar.read (sgn c*tval U p d)) η := by
  apply h.sample (by simp [internal])
  intro i hi
  rw [Logic.Table.eqn,tval,delta,delta,feq _ (by simp [hi]),feq _ (by simp [hi])]

theorem delay (c : Bool) :
    Around U readings (time c) ((M) p (if c then time false else clock)) η ∧
    Around U readings (weightCopy c) ((M) p (if c then weightCopy false else weight)) η := by
  constructor
  · rw [← read_of_mem (Logic.Table.mean_unit h.legal (if c then time false else clock))]
    apply h.sample (by simp [internal])
    intro i hi
    rw [Logic.Table.eqn,feq _ (by cases c <;> simp [hi])]
  rw [← read_of_mem (Logic.Table.mean_unit h.legal (if c then weightCopy false else weight))]
  apply h.sample (by simp [internal])
  intro i hi
  rw [Logic.Table.eqn,feq _ (by cases c <;> simp [hi])]

theorem magnitude (d : Bool) :
    Around U readings (mag d) (Calendar.read ((M) p (part d true)+(M) p (part d false))) η := by
  apply h.sample (by simp [internal])
  intro i hi
  rw [Logic.Table.eqn,feq _ (by simp [hi]),feq _ (by simp [hi])]

theorem transfer (d : Bool) : Around U readings (carry d) ((M) p (mag d)) η := by
  rw [← read_of_mem (Logic.Table.mean_unit h.legal (mag d))]
  apply h.sample (by simp [internal])
  intro i hi
  rw [Logic.Table.eqn,feq _ (by simp [hi])]

theorem offset (d : Bool) : Around U readings (offsetGate d)
    (Calendar.read ((sgn d*delta ((M) p) mag-(M) p (time true)+(M) p (weightCopy true))/2)) η := by
  apply h.sample (by simp [internal])
  intro i hi
  rw [Logic.Table.eqn,delta,delta,feq _ (by simp [hi]),feq _ (by simp [hi]),
    feq _ (by simp [hi]),feq _ (by simp [hi])]

end On

end Relay
end Calendar
end Competing
