module
public import Solutions.Assembly.Line

/-! Homogeneous clips. Saturating φ at one and then taking the
minimum with the current scale implements saturation at that scale.
A final paired subtraction eliminates data on a vanishing scale
even under a common nonpositive power offset. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Function
open scoped Classical
namespace Competing.Calendar.Assembly
open Machine
variable {I : Type} {v u p a b : ℝ}

def U (v : ℝ) := v ∈ Set.Icc (0:ℝ) 1

theorem U.range (h : U v) : 0 ≤ v ∧ v ≤ 1 := h
theorem U.mul (h : U v) (g : U u) : U (v*u) :=
  ⟨mul_nonneg h.1 g.1,(mul_le_of_le_one_right h.1 g.2).trans h.2⟩
theorem U.read (h : U v) : Calendar.read v = v := read_of_mem h
theorem U.half (h : U v) : U (v/2) := by constructor <;> linarith [h.1,h.2]
theorem uz : U 0 := ⟨le_rfl,zero_le_one⟩
theorem uo : U 1 := ⟨zero_le_one,le_rfl⟩

def gate (p x : ℝ) := read (x+p-1)
@[simp] theorem gate_one (x) : gate 1 x = read x := by simp [gate]
theorem gate_off (hp : p ≤ 1) (ha : a ≤ 0) : gate p a = 0 :=
  read_zero (by linarith)
theorem gate_le (hp : p ≤ 1) (ha : U a) : gate p a ≤ a :=
  (read_mono (show a+p-1 ≤ a by linarith)).trans_eq ha.read

theorem min_gate (ha : U a) (hb : 0 ≤ b) :
    read (a-read (a-b)) = min a b := by
  rcases le_total a b with h|h
  · rw [read_zero (by linarith : a-b ≤ 0),sub_zero,ha.read,min_eq_left h]
  have hd : U (a-b) := ⟨sub_nonneg.mpr h,by linarith [ha.2]⟩
  rw [hd.read,sub_sub_cancel,min_eq_right h]
  exact read_of_mem ⟨hb,h.trans ha.2⟩

theorem scale_clip (hv : U v) (x : ℝ) : min (read (v*x)) v = v * read x := by
  rcases le_total x 0 with h|h
  · rw [read_zero h,read_zero (mul_nonpos_of_nonneg_of_nonpos hv.1 h),min_eq_left hv.1,mul_zero]
  rcases le_total x 1 with hx|hx
  · have hu : U x := ⟨h,hx⟩
    rw [(hv.mul hu).read,hu.read,min_eq_left (mul_le_of_le_one_right hv.1 hx)]
  have h₁ : v ≤ read (v*x) := hv.read.symm.trans_le
    (read_mono (le_mul_of_one_le_right hv.1 hx))
  rw [min_eq_right h₁,read_one hx,mul_one]

inductive Slot (I : Type)
  | scale
  | weight
  | data (i : I)
  deriving Fintype

inductive Form (I : Type)
  | input (i : Slot I)
  | op (a : ℚ) (x : Form I) (b : ℚ) (y : Form I) (c : ℚ) (z : Form I)

namespace Form

def eval (p : ℝ) (r : Slot I → ℝ) : Form I → ℝ
  | input i => r i
  | op a x b y c z => gate p (a*eval p r x + b*eval p r y + c*eval p r z)

def pass (x : Form I) := op 1 x 0 x 0 x
def sub (x y : Form I) := op 1 x (-1) y 0 x
def cap (x : Form I) := sub (pass x) (sub x (input .scale))

theorem unit (p) {r : Slot I → ℝ} (hr : ∀ i, U (r i)) (x : Form I) :
    U (eval p r x) := by cases x;exact hr _;exact read_le _

@[simp] theorem eval_pass (p r) (x : Form I) :
    eval p r (pass x) = gate p (eval p r x) := by simp [pass,eval]
@[simp] theorem eval_sub (p r) (x y : Form I) :
    eval p r (sub x y) = gate p (eval p r x-eval p r y) := by simp [sub,eval,sub_eq_add_neg]

theorem capped {r : Slot I → ℝ} (hr : ∀ i, U (r i)) (x : Form I) :
    eval 1 r (cap x) = min (eval 1 r x) (r .scale) := by
  rw [cap,eval_sub,eval_pass,eval_sub,eval,gate_one,gate_one,gate_one,(unit 1 hr x).read]
  exact min_gate (unit 1 hr x) (hr _).1

theorem silent {r : Slot I → ℝ} (hp : p ≤ 1) (hs : r .scale = 0) (x : Form I) :
    eval p r (cap x) = 0 := by
  rw [cap,eval_sub,eval_pass,eval_sub,eval,hs,sub_zero,sub_self,gate_off hp le_rfl]

theorem dark (hp : p ≤ 1) (x : Form I) : eval p (fun _ => 0) x = 0 := by
  induction x with
  | input => rfl
  | op _ _ _ _ _ _ ha hb hc =>
    rw [eval,ha,hb,hc]
    exact gate_off hp (by simp)

end Form
end Competing.Calendar.Assembly
