module
public import Solutions.Machine.Uniform

/-! Finite-control alternatives. One digital tag selects the
active bank. Inactive banks are filled with zeros. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Function
namespace Competing.Calendar.Machine
variable {X Y Z W : Type} [Reg X] [Reg Y] [Reg Z] [Reg W]


theorem Expr.unit {I} (v : I → ℝ) (hv : ∀ i, v i ∈ Set.Icc (0:ℝ) 1)
    (e : Expr I) : e.eval v ∈ Set.Icc (0:ℝ) 1 := by
  cases e
  · exact hv _
  · exact read_le _
  exact read_le _

def eitherCode : X ⊕ Y → Unit ⊕ Port X ⊕ Port Y → ℝ
  | .inl x => Sum.elim (fun _ => 1) (Sum.elim (code x) (fun _ => 0))
  | .inr y => Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) (code y))

instance sum : Reg (X ⊕ Y) where
  Port := Unit ⊕ Port X ⊕ Port Y
  code := eitherCode
  unit z i := by
    cases z <;> rcases i with (_|_|_) <;> first | exact Reg.unit _ _ | simp [eitherCode]

namespace Simple

theorem inl {f : X → Y} (hf : Simple f) : Simple (fun x => (Sum.inl (f x) : Y ⊕ Z)) := by
  rintro (_|i|_)
  · exact ⟨.const 1,fun _ => read_one (by norm_num)⟩
  · exact hf i
  exact ⟨.const 0,fun _ => read_zero (by norm_num)⟩

theorem inr {f : X → Z} (hf : Simple f) : Simple (fun x => (Sum.inr (f x) : Y ⊕ Z)) := by
  rintro (_|_|i)
  · exact ⟨.const 0,fun _ => read_zero (by norm_num)⟩
  · exact ⟨.const 0,fun _ => read_zero (by norm_num)⟩
  exact hf i

theorem sum {f : X → Z} {g : Y → Z} (hf : Simple f) (hg : Simple g) :
    Simple (Sum.elim f g) := by
  intro i
  obtain ⟨e,he⟩ := hf i
  obtain ⟨d,hd⟩ := hg i
  let castF : Port X → Expr (Port (X ⊕ Y)) := fun j => .input (.inr (.inl j))
  let castG : Port Y → Expr (Port (X ⊕ Y)) := fun j => .input (.inr (.inr j))
  let tag : Expr (Port (X ⊕ Y)) := .input (.inl ())
  let u := e.bind castF
  let v := d.bind castG
  refine ⟨.mix 1 (.mix 1 u 1 tag (-1)) 1 (.mix 1 v (-1) tag 0) 0,?_⟩
  rintro (x|y)
  · have h₁ : u.eval (code (Sum.inl x : X ⊕ Y)) = code (f x) i := by
      rw [show u = e.bind castF from rfl,Expr.replace];exact he _
    have h₂ := (v.unit _ (Reg.unit (Sum.inl x : X ⊕ Y))).2
    have h₃ : tag.eval (code (Sum.inl x : X ⊕ Y)) = 1 := rfl
    simp only [Expr.eval,h₁,h₃,Sum.elim_inl,Rat.cast_one,Rat.cast_zero,Rat.cast_neg,
      mul_one,one_mul,add_zero,add_neg_cancel_right]
    rw [read_of_mem (Reg.unit _ _),read_zero
      (by linarith : v.eval (code (Sum.inl x : X ⊕ Y)) + -1 ≤ 0),
      add_zero,read_of_mem (Reg.unit _ _)]
  have h₁ := (u.unit _ (Reg.unit (Sum.inr y : X ⊕ Y))).2
  have h₂ : v.eval (code (Sum.inr y : X ⊕ Y)) = code (g y) i := by
    rw [show v = d.bind castG from rfl,Expr.replace];exact hd _
  have h₃ : tag.eval (code (Sum.inr y : X ⊕ Y)) = 0 := rfl
  simp only [Expr.eval,h₂,h₃,Sum.elim_inr,Rat.cast_one,Rat.cast_zero,Rat.cast_neg,
    mul_zero,one_mul,add_zero]
  rw [read_zero (by linarith : u.eval (code (Sum.inr y : X ⊕ Y)) + -1 ≤ 0),
    zero_add,read_of_mem (Reg.unit _ _),read_of_mem (Reg.unit _ _)]

end Simple
end Competing.Calendar.Machine
