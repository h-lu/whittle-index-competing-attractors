module
public import Solutions.Opening.Rest

/-! A positive lock needs only a few controller readings. In particular no quietness of the input tape or the reader is imposed on this side. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Function
open scoped Classical
namespace Competing.Calendar
namespace Logic.Table
open Gate
variable {Y : Type} [Fintype Y] {U : Table Y}
local notation "nn" => U.circuit.n
variable {i : Fin U.circuit.n} {g : Gate Y} {x y : Fin U.circuit.n → ℝ}

def highGuard (g : Gate Y) := g = power ∨ g = mute ∨ g = latch true
def lowGuard (g : Gate Y) := g = alarm ∨ g = fire ∨ g = conflict ∨ g = latch false
def Holds (U : Table Y) (x : Fin U.circuit.n → ℝ) :=
  (∀ i, highGuard (U.circuit.group i) → x i = 1) ∧
  (∀ i, lowGuard (U.circuit.group i) → x i = 0)

theorem power_eq (hx : U.Holds x) (hg : highGuard g) (i : Fin nn) : U.inputRow x i g = 1 := by
  apply fed
  · rcases hg with rfl|rfl|rfl <;> simp
  exact fun j hj => hx.1 _ (hj.symm ▸ hg)

theorem low_eq (hx : U.Holds x) (hg : lowGuard g) (i : Fin nn) : U.inputRow x i g = 0 :=
  fed_zero i (fun _ hj => hx.2 _ (hj.symm ▸ hg))

theorem lit_high (hg : U.Gains) (hx : U.Legal x) (hp : U.Holds x) (y : Fin nn → ℝ)
    (hi : highGuard (U.circuit.group i)) :
    2 ≤ U.circuit.net x y i ∧ ext (U.circuit.group i) = false := by
  have hh := power_eq hp (g := power) (Or.inl rfl) i
  have hl := power_eq hp (g := latch true) (Or.inr (Or.inr rfl)) i
  have he := fed_unit hx i
  rw [net_eq]
  rcases hi with hi|hi|hi <;> rw [hi,eqn] <;> refine ⟨?_,rfl⟩
  · linarith [(he outside).1]
  · linarith
  norm_num [sgn,sign,delta,hl]
  linarith [(he (carry true)).1,(he (carry false)).2,(he (offsetGate true)).2,
    (he (ready 19)).1,hg.lock]

theorem lit_low (hg : U.Gains) (hx : U.Legal x) (hp : U.Holds x)
    (hy : U.Rest y) (hi : lowGuard (U.circuit.group i)) :
    U.circuit.net x y i ≤ -2 ∧ ext (U.circuit.group i) = false := by
  have hh := power_eq hp (g := power) (Or.inl rfl) i
  have hm := power_eq hp (g := mute) (Or.inr (Or.inl rfl)) i
  have hl := low_eq hp (g := latch false) (by simp [lowGuard]) i
  have ha := low_eq hp (g := alarm) (by simp [lowGuard]) i
  have hc := low_eq hp (g := conflict) (by simp [lowGuard]) i
  have ho : U.inputRow y i power = 0 :=
    fed_zero i (fun j hj => hy j (by simp [hj]))
  have he := fed_unit hx i
  rw [net_eq]
  rcases hi with hi|hi|hi|hi <;> rw [hi,eqn] <;> refine ⟨?_,rfl⟩
  · linarith
  · linarith
  · linarith
  norm_num [sgn,sign,delta,hl,hm]
  linarith [(he (carry true)).1,(he (carry false)).2,(he (offsetGate false)).1,
    (he (ready 19)).2,hg.lock]

end Logic.Table
end Competing.Calendar
