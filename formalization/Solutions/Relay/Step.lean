module
public import Solutions.Relay.Single

/-! The noisy gate update before clipping. The external gate is treated separately because it samples a whole marker history. -/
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

def internal (g : Gate I) := g ≠ input ∧ g ≠ outside

def step (U : Logic.Table I) (p q z : Fin U.circuit.n → ℝ) (η : ℝ) :=
  ∀ i, internal (U.circuit.group i) →
    |z i - U.circuit.net p q i| ≤ η

def pre (U : Logic.Table I) (w δ : ℚ) (y : ℕ → ℝ) (t : ℕ) (i : Fin U.circuit.n) :=
  (U.circuit.layout.board w δ).raw i (y (t+slot i.succ))

theorem read_pre (t : ℕ) : Calendar.read ∘ pre U w δ y t = O t := rfl

theorem noExt (hh : internal ((C).group i)) (t : ℕ) :
    (B).extInput i v t = 0 := by
  have hp : Logic.Table.ext ((C).group i) = false := by
    generalize (C).group i = x at *
    cases x <;> first | rfl | exact (hh.2 rfl).elim
  change (if Logic.Table.ext ((C).group i) then 12 else (0:ℝ)) * _ = _
  simp [hp]

namespace Course
variable (h : Course U w δ β y T)
include h

theorem rough (ht : 2*S ≤ t) (hb : t+H ≤ T) (he : t ≡ 0 [MOD H]) (hv : Hot nn y t)
    (hi : (C).group i ≠ input) :
    |pre U w δ y t i - ((C).net (O (t-L)) (O (t-L-H)) i +
      (B).extInput i v (t+slot i.succ))| ≤ 3/5 := by
  rw [pre,h.slot_eq ht hb he hi]
  obtain ⟨hl,hu⟩ := abs_le.mp (h.win.input (O (t-L)) (Logic.Table.rowLegal w δ y _))
  have hl' := h.win.shiftSmall (by have := span_pos nn;omega : S+1 ≤ t+slot i.succ)
    (by have := slot_lt i.succ;omega) (hv.heat_one (by omega) i)
  rw [abs_le];constructor <;> linarith [(abs_le.mp hl').1,(abs_le.mp hl').2]

theorem coarse (ht : 2*S ≤ t) (hb : t+H ≤ T) (he : t ≡ 0 [MOD H]) (hv : Hot nn y t) :
    step U (O (t-L)) (O (t-L-H)) (pre U w δ y t) (3/5) := by
  intro i hi
  simpa only [noExt hi,add_zero] using h.rough ht hb he hv hi.1

theorem outside_one (ht : 2*S ≤ t) (hb : t+H ≤ T) (he : t ≡ 0 [MOD H]) (hv : Bright nn y t)
    (hi : (C).group i = outside) : O t i = 1 := by
  have hh : Hot nn y t := by intro k hk hu hr;rw [hv k hk hu hr];norm_num
  have hw := h.rough ht hb he hh (i := i) (by simp [hi])
  rw [Logic.Table.net_eq,hi,Logic.Table.eqn] at hw
  have hf : (B).extInput i v (t+slot i.succ) = 12 := by
    change (if Logic.Table.ext ((C).group i) then 12 else (0:ℝ)) * _ = _
    rw [hi,hv.high (by omega),mul_one];rfl
  have hg : g₂ 0 = 0 := read_zero (by norm_num)
  rw [hg,hf] at hw
  exact read_one (by linarith [(abs_le.mp hw).1] : 1 ≤ pre U w δ y t i)

end Course

end Relay
end Calendar
end Competing
