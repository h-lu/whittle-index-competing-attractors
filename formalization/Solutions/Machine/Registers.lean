module
public import Solutions.Calendar.Signals

/-! Finite register encodings. Expressions have only rational
coefficients and unit clips. A value need not be from a finite type. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Function
namespace Competing.Calendar.Machine

class Reg (X : Type) where
  Port : Type
  [fin : Fintype Port]
  code : X → Port → ℝ
  unit : ∀ x i, code x i ∈ Set.Icc (0:ℝ) 1

attribute [instance_reducible, instance] Reg.fin
abbrev Port (X : Type) [Reg X] := Reg.Port X
export Reg (code)

inductive Expr (I : Type)
  | input : I → Expr I
  | const : ℚ → Expr I
  | mix : ℚ → Expr I → ℚ → Expr I → ℚ → Expr I

namespace Expr
variable {I J : Type}

def eval (v : I → ℝ) : Expr I → ℝ
  | input i => v i
  | const a => read a
  | mix a x b y c => read (a*eval v x + b*eval v y + c)

def bind (f : I → Expr J) : Expr I → Expr J
  | input i => f i
  | const a => const a
  | mix a x b y c => mix a (bind f x) b (bind f y) c

theorem replace (e : Expr I) (f : I → Expr J) (v : J → ℝ) :
    (e.bind f).eval v = e.eval (fun i => (f i).eval v) := by
  induction e <;> simp_all [eval,bind]

def lin (a : ℚ) (x : Expr I) (b : ℚ) := mix a x 0 x b
@[simp] theorem eval_lin (a x b) (v : I → ℝ) :
    eval v (lin a x b) = read (a*eval v x+b) := by simp [lin,eval]
end Expr

variable {X Y Z W : Type} [Reg X] [Reg Y] [Reg Z] [Reg W]

instance : Reg (X × Y) where
  Port := Port X ⊕ Port Y
  code z := Sum.elim (code z.1) (code z.2)
  unit z i := by cases i <;> exact Reg.unit _ _

def bit : Bool → ℝ := fun b => if b then 1 else 0
instance : Reg Bool where
  Port := Unit
  code b _ := bit b
  unit b _ := by cases b <;> simp [bit]

abbrev Analog := Set.Icc (0:ℝ) 1
def clip (x : ℝ) : Analog := ⟨read x,read_le _⟩

instance : Reg Analog where
  Port := Unit
  code r _ := r.val
  unit r _ := r.property

def Componentwise (f : X → ℝ) :=
  ∃ e : Expr (Port X), ∀ x, e.eval (code x) = f x

def Simple (f : X → Y) : Prop := ∀ i, Componentwise fun x => code (f x) i

namespace Componentwise
variable {f g : X → ℝ}

theorem input (i : Port X) : Componentwise (fun x : X => code x i) :=
  ⟨.input i,fun _ => rfl⟩

theorem mix (a b c : ℚ) (hf : Componentwise f) (hg : Componentwise g) :
    Componentwise (fun x => read (a*f x+b*g x+c)) := by
  obtain ⟨e,he⟩ := hf
  obtain ⟨d,hd⟩ := hg
  exact ⟨.mix a e b d c,fun x => by rw [Expr.eval,he,hd]⟩

theorem lin (a b : ℚ) (hf : Componentwise f) :
    Componentwise (fun x => read (a*f x+b)) := by
  obtain ⟨e,he⟩ := hf
  exact ⟨.lin a e b,fun x => by rw [Expr.eval_lin,he]⟩

theorem congr (hf : Componentwise f) (h : ∀ x, f x = g x) : Componentwise g :=
  funext h ▸ hf

theorem comp {g : Y → X} (hf : Componentwise f) (hg : Simple g) :
    Componentwise (fun x => f (g x)) := by
  obtain ⟨e,he⟩ := hf
  choose z hz using hg
  refine ⟨e.bind z,fun x => ?_⟩
  rw [Expr.replace,show (fun i => (z i).eval (code x)) = code (g x) from funext (fun i => hz i x),he]

end Componentwise

namespace Simple

theorem id : Simple (fun x : X => x) := fun i => Componentwise.input i
theorem fst : Simple (fun x : X × Y => x.1) := fun i => ⟨.input (.inl i),fun _ => rfl⟩
theorem snd : Simple (fun x : X × Y => x.2) := fun i => ⟨.input (.inr i),fun _ => rfl⟩

theorem comp {f : Y → Z} {g : X → Y} (hf : Simple f) (hg : Simple g) :
    Simple (fun x => f (g x)) := fun i => (hf i).comp hg

theorem pair {f : X → Y} {g : X → Z} (hf : Simple f) (hg : Simple g) :
    Simple (fun x => (f x,g x)) := by
  rintro (i|i)
  · exact hf i
  exact hg i

theorem left {f : X → Y × Z} (hf : Simple f) : Simple fun x => (f x).1 := fst.comp hf
theorem right {f : X → Y × Z} (hf : Simple f) : Simple fun x => (f x).2 := snd.comp hf

theorem bool (b : Bool) : Simple (fun _ : X => b) :=
  fun _ => ⟨.const (if b then 1 else 0),fun _ => by
    change read _ = bit b
    cases b <;> norm_num [read,Memory.clip,bit]⟩

end Simple
end Competing.Calendar.Machine
