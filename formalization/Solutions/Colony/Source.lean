module
public import Solutions.Colony.Draw
public import Solutions.Chance.Transpose

/-! The one-label randomness, with the exact reset distribution and
independent pairs for all possible controller states. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Function
open scoped Classical
namespace Competing

open Memory Memory.Node
namespace Colony
variable {m p N K L t u : ℕ}

open Mass Birth
def coin : Chance Bool := Chance.weights (fun _ => 1/2)
  (by intros;norm_num) (by rw [Fintype.sum_bool];norm_num)
theorem fair (f : Bool → ℝ) : coin.E f = (f true + f false)/2 := by
  rw [coin,Chance.E_weights,Fintype.sum_bool];ring

variable {P : Plan m p} (h : P.Admissible)
def wgt (P : Plan m p) (d : Option (Node m p)) : ℝ :=
  match d with
  | none => P.ρ
  | some z => coeff P.device.reset z

def reset : Chance (Option (Node m p)) :=
  Chance.weights (wgt P)
    (fun d => by
      cases d with
      | none => exact Rat.cast_nonneg.mpr h.survive.le
      | some z => exact Rat.cast_nonneg.mpr (h.legal.reset_pos _).le)
    (by
      rw [Fintype.sum_option]
      change (P.ρ:ℝ) + (∑ z, (coeff P.device.reset z:ℝ)) = 1
      rw [← Rat.cast_sum,total,h.legal.reset_total]
      change (↑(1-64*P.ε : ℚ):ℝ) + ↑(64*P.ε:ℚ) = 1
      push_cast;ring)

theorem reset_test (f : Option (Node m p) → ℝ) :
    (reset h).E f = (P.ρ:ℝ)*f none + ∑ z, (coeff P.device.reset z:ℝ)*f (some z) := by
  rw [reset,Chance.E_weights,Fintype.sum_option];rfl

def joint (i : Ctrl m) := Chance.rational (h.valid i).law
def reserve (p : ℕ) := Chance.rational (flat_prob (Word p))

def background : Chance (Back m p) :=
  (reset h).bind fun d => (Chance.batch (joint h)).bind fun z =>
    (reserve p).map fun w => ⟨d,z,w⟩

def source : Chance (Draw m p) := (background h).bind fun r => coin.map (Prod.mk r)

theorem draw (f : Draw m p → ℝ) :
    (source h).E f = (reset h).E fun d => (Chance.batch (joint h)).E fun z =>
    (reserve p).E fun w => coin.E fun a => f (⟨d,z,w⟩,a) := rfl

theorem dest_law (f : Option (Node m p) → ℝ) :
    (source h).E (fun e => f e.1.dest) = (reset h).E f := by
  rw [draw];simp only [Chance.const]

theorem reset_rate : (source h).pr (fun e => e.1.dest ≠ none) = 64*(P.ε:ℝ) := by
  rw [Chance.pr,dest_law h (fun d => Chance.ind (d ≠ none)),reset_test]
  simp only [ne_eq,not_true_eq_false,Chance.no,reduceCtorEq,not_false_eq_true,Chance.yes,
    mul_zero,zero_add,mul_one,← Rat.cast_sum,total,h.legal.reset_total]
  change (↑(64*P.ε:ℚ):ℝ) = _
  push_cast;rfl

theorem birth_test (i : Ctrl m) (a : Bool) (f : Word p → ℚ) :
    (joint h i).E (fun z => (f (choose (ref i) a (sanitize (P.move i) z)) : ℝ)) =
      (P.device.birth i a f : ℝ) := by
  rw [joint,Chance.cast_E]
  congr 1
  change P.pair i _ = outcome (P.pair i) (ref i) a f
  rw [← basis]
  have he : outcome (P.pair i) (ref i) a f = P.pair i (fun z => f (choose (ref i) a z)) := by
    unfold outcome choose;split <;> rfl
  rw [he,← basis (P.pair i) (fun z => f (choose (ref i) a z))]
  refine sum_congr rfl fun z _ => ?_
  rcases (plus_coeff (h.valid i).law.1 z).eq_or_lt with hz|hz
  · rw [← hz,zero_mul,zero_mul]
  rw [sanitize,ite_eq_left ((h.valid i).support z hz)]

end Colony
end Competing
