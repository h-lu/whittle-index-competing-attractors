module
public import Solutions.Relay.Switch

/-! Before the power threshold, all twenty delay groups and both latches remain exactly off. -/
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

local notation "M" => Circuit.avg C
local notation "readings" => Calendar.read ∘ z
variable {x : ℝ}

structure Sleeping (U : Logic.Table I) (p : Fin U.circuit.n → ℝ) : Prop where
  delay : ∀ d, Group U p (ready d) 0
  low : ∀ b, Group U p (latch b) 0
  fire : Group U p Gate.fire 0
  bell : Group U p alarm 0
  conflict : Group U p Gate.conflict 0
  mute : Group U p Gate.mute 0
  clock : Group U p Gate.clock 0
  tape : Group U p Gate.tape 0

theorem rest_group (h : U.Rest p) (hg : g ≠ input) : Group U p g 0 :=
  fun i hi => h _ (by rwa [hi])

theorem sleeping (h : U.Rest p) : Sleeping U p :=
  ⟨fun _ => rest_group h (by simp),fun _ => rest_group h (by simp),rest_group h (by simp),
   rest_group h (by simp),rest_group h (by simp),rest_group h (by simp),
   rest_group h (by simp),rest_group h (by simp)⟩

namespace step
variable (hg : U.Gains) (h : step U p q z η) (he : η ≤ 3/5) (hp : U.Legal p) (hq : U.Legal q)
include h

theorem slow (he' : η ≤ 1/4) (hm : (M) p power ≤ 4/10) :
    Group U readings (ready 0) 0 := by
  apply h.off (by simp [internal])
  intro i hi
  rw [Logic.Table.eqn,show (Logic.Table.earlier 0 : Gate I) = power from rfl,feq p (by simp [hi])]
  linarith

include he
theorem no_conflict (hm : (M) p power + (M) q power ≤ 14/10) :
    Group U readings Gate.conflict 0 := by
  apply h.off (by simp [internal])
  intro i hi
  rw [Logic.Table.eqn,feq p (by simp [hi]),feq q (by simp [hi])]
  linarith

theorem delay_off {d : Fin 20} (hd : Group U p (Logic.Table.earlier d) 0) :
    Group U readings (ready d) 0 := by
  apply h.off (by simp [internal])
  intro i hi
  rw [Logic.Table.eqn,hd.zero]
  linarith

theorem delay_on {d : Fin 20} (hd : Group U p (Logic.Table.earlier d) 1) :
    Group U readings (ready d) 1 := by
  apply h.force (by simp [internal])
  intro i hi
  rw [Logic.Table.eqn,hd.fed (by unfold Logic.Table.earlier;split <;> simp)]
  linarith

include hp hg in
theorem lock_off {d : Bool} (hd : Group U p (ready 19) 0) (hl : Group U p (latch d) 0) :
    Group U readings (latch d) 0 := by
  apply h.off (by simp [internal])
  intro i hi
  rw [Logic.Table.eqn,hl.zero,hd.zero]
  have h₁ := Logic.Table.fed_unit hp i (carry true)
  have h₂ := Logic.Table.fed_unit hp i (carry false)
  have h₃ := (Logic.Table.fed_unit hp i (offsetGate d)).1
  have h₄ := mul_nonneg (by linarith [hg.lock] : (0:ℝ) ≤ 2*U.S) (Logic.Table.fed_unit hp i mute).1
  cases d <;> norm_num [sgn,sign,delta] at * <;> linarith

include hg hp hq in
theorem sleep (he' : η ≤ 1/4) (hs : Sleeping U p) (hm : (M) p power ≤ 4/10) :
    Sleeping U readings := by
  refine ⟨fun d => ?_,fun _ => h.lock_off hg he hp (hs.delay 19) (hs.low _),h.quiet he hs.bell,
    h.disarmed he hs.bell hs.conflict (by rw [(hs.low _).avg];norm_num),
    h.no_conflict he (by linarith [(Logic.Table.mean_unit hq power).2]),
    h.openGate he (by rw [(hs.low _).avg];norm_num),?_,?_⟩
  · by_cases hd : d.val = 0
    · rw [show d = 0 from Fin.ext hd]
      exact h.slow he' hm
    apply h.delay_off he
    rw [Logic.Table.earlier,ite_eq_right hd]
    exact hs.delay _
  · apply h.off (by simp [internal])
    intro i hi
    rw [Logic.Table.eqn,hs.clock.zero,hs.mute.zero,feq p (by simp [hi])]
    nlinarith [show (0:ℝ) ≤ U.R by linarith [hg.rate]]
  apply h.off (by simp [internal])
  intro i hi
  rw [Logic.Table.eqn,hs.mute.zero,feq p (by simp [hi])]
  linarith [(Logic.Table.fed_unit hp i input).1]
end step

end Relay
end Calendar
end Competing
