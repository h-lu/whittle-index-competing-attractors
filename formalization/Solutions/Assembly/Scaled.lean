module
public import Solutions.Assembly.Form

/-! Compile unit-register expressions. Scale and selection weight
are returned on their own channels, with no access to each other. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Function
open scoped Classical
namespace Competing.Calendar.Assembly
open Machine
variable {I : Type} {v u p a b : ℝ}

def packed (v u : ℝ) (x : I → ℝ) : Slot I → ℝ
  | .scale => v
  | .weight => u
  | .data i => v*x i

theorem packed_unit (hv : U v) (hu : U u) {x : I → ℝ} (hx : ∀ i, U (x i)) :
    ∀ i, U (packed v u x i) := by
  rintro (_|_|i)
  · exact hv
  · exact hu
  exact hv.mul (hx i)

namespace Form

def linear (a : ℚ) (x : Form I) (b : ℚ) (y : Form I) (c : ℚ) :=
  cap (op a x b y c (input .scale))

def translate : Expr I → Form I
  | .input i => input (.data i)
  | .const c => linear 0 (input .scale) 0 (input .scale) c
  | .mix a x b y c => linear a (translate x) b (translate y) c

theorem exact_linear (hv : U v) (hu : U u) {x : I → ℝ} (hx : ∀ i, U (x i))
    {y z : Form I} (ha : eval 1 (packed v u x) y = v*a) (hb : eval 1 (packed v u x) z = v*b)
    (c d e : ℚ) :
    eval 1 (packed v u x) (linear c y d z e) = v*read (c*a+d*b+e) := by
  rw [linear,capped (packed_unit hv hu hx),eval,ha,hb,eval,gate_one]
  change min (read (_ + (e:ℝ)*v)) v = _
  rw [← scale_clip hv]
  congr 2
  ring

theorem scaled (hv : U v) (hu : U u) {x : I → ℝ} (hx : ∀ i, U (x i)) (e : Expr I) :
    eval 1 (packed v u x) (translate e) = v*e.eval x := by
  induction e with
  | input => rfl
  | const c =>
    have hs : eval 1 (packed v u x) (input .scale) = v*1 := (mul_one _).symm
    simpa [translate,Expr.eval] using exact_linear hv hu hx hs hs 0 0 c
  | mix _ _ _ _ _ hy hz => exact exact_linear hv hu hx hy hz _ _ _

end Form

inductive Source | blank | tape | cold

structure Spec (I : Type) where
  logic : I → Expr I
  source : I → Source
  out : Bool → I

namespace Spec
variable (S : Spec I)

def compute (x : I → ℝ) (i : I) := (S.logic i).eval x

def root : Slot I → Form I
  | .scale => .input .scale
  | .weight => .input .weight
  | .data i => .cap (.translate (S.logic i))

def send (p : ℝ) (r : Slot I → ℝ) (i : Slot I) := Form.eval p r (S.root i)

theorem exact_send (hv : U v) (hu : U u) {x : I → ℝ} (hx : ∀ i, U (x i)) :
    S.send 1 (packed v u x) = packed v u (S.compute x) := by
  funext i
  cases i with
  | scale | weight => rfl
  | data i =>
    rw [send,root,Form.capped (packed_unit hv hu hx),Form.scaled hv hu hx]
    exact min_eq_left (mul_le_of_le_one_right hv.1 ((S.logic i).unit x hx).2)

theorem silent_send (hp : p ≤ 1) {r} (hs : r Slot.scale = 0) (i : I) :
    S.send p r (.data i) = 0 := Form.silent hp hs _

theorem dark (hp : p ≤ 1) : S.send p (fun _ => 0) = (fun _ => 0) :=
  funext fun _ => Form.dark hp _

end Spec
end Competing.Calendar.Assembly
