module
public import Solutions.Machine.Total

/-! Primitive recursion on digital registers. The number of physical
registers is fixed when the primitive recursive map is compiled. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Function
namespace Competing.Calendar.Machine

open List.Vector
abbrev Vec := List.Vector ℕ
variable {n : ℕ} {X : Type} [Reg X]

instance : Reg (Vec n) where
  Port := Fin n
  code v i := unary (v.get i)
  unit _ _ := unary_bound _

namespace Simple

theorem empty : Simple (fun _ : X => (nil : Vec 0)) := fun i => Fin.elim0 i

theorem get (j : Fin n) : Simple (fun v : Vec n => v.get j) :=
  fun _ => ⟨.input j,fun _ => rfl⟩

theorem head : Simple (fun v : Vec (n+1) => v.head) := by
  simpa [get_zero] using get (0 : Fin (n+1))

theorem tail : Simple (fun v : Vec (n+1) => v.tail) := by
  intro i
  exact ⟨.input (Fin.succ i),fun v => congrArg unary (get_tail_succ v i).symm⟩

theorem cons : Simple (fun z : ℕ × Vec n => z.1 ::ᵥ z.2) := by
  intro i
  change Fin (n+1) at i
  cases i using Fin.cases with
  | zero => exact ⟨.input (.inl ()), fun z => by
      change unary z.1 = unary ((z.1 ::ᵥ z.2).get 0)
      simp⟩
  | succ j => exact ⟨.input (.inr j), fun z => by
      change unary (z.2.get j) = unary ((z.1 ::ᵥ z.2).get j.succ)
      simp⟩

end Simple

namespace Total
theorem vector {g : X → Vec n} (h : ∀ i, Total fun x => (g x).get i) : Total g := by
  induction n with
  | zero =>
    exact Simple.empty.total.congr (fun _ => Subsingleton.elim _ _)
  | succ n ih =>
    have hh := ih (g := fun x => (g x).tail)
      (fun i => (h i.succ).congr fun x => (get_tail_succ (g x) i).symm)
    refine (Simple.cons.total.comp ((h 0).pair hh)).congr ?_
    intro x
    rw [get_zero,cons_head_tail]

theorem primitive {f : Vec n → ℕ} (h : Nat.Primrec' f) : Total f := by
  induction h with
  | zero => exact (Simple.nat _).total
  | succ => exact Simple.head.inc.total
  | get i => exact (Simple.get i).total
  | comp g _ _ hf hg =>
    exact hf.comp (vector fun i => (hg i).congr fun x => (get_ofFn (fun j => g j x) i).symm)
  | @prec n f g _ _ hf hg =>
    let r (v : Vec (n+1)) (i : ℕ) : ℕ := i.rec (f v.tail) fun y a => g (y ::ᵥ a ::ᵥ v.tail)
    let b := fun z : Vec (n+1) × ℕ × ℕ => g (z.2.1 ::ᵥ z.2.2 ::ᵥ z.1.tail)
    have hb : Total b := hg.comp (Simple.cons.comp (Simple.snd.left.pair
      (Simple.cons.comp (Simple.snd.right.pair (Simple.tail.comp Simple.fst))))).total
    exact repeatSteps r Simple.head.total (hf.comp Simple.tail.total) hb (fun _ _ => rfl)

theorem triple {f : ℕ × ℕ × ℕ → ℕ} (h : Primrec f) : Total f := by
  let g := fun v : Vec 3 => f (v.head,v.tail.head,v.tail.tail.head)
  have hg : Primrec g := h.comp (Primrec.vector_head.pair
    ((Primrec.vector_head.comp Primrec.vector_tail).pair
      (Primrec.vector_head.comp (Primrec.vector_tail.comp Primrec.vector_tail))))
  have ht : Simple (fun z : ℕ × ℕ × ℕ => z.1 ::ᵥ z.2.1 ::ᵥ z.2.2 ::ᵥ nil) :=
    Simple.cons.comp (Simple.fst.pair (Simple.cons.comp (Simple.snd.left.pair
      (Simple.cons.comp (Simple.snd.right.pair Simple.empty)))))
  exact (primitive (Nat.Primrec'.prim_iff.mpr hg)).comp ht.total

end Total
end Competing.Calendar.Machine
