module
public import Solutions.Assembly.Window

/-! Instantiate the scaled compiler with the digital controller.
The left summand needs just two nonzero injection ports, one
constant and one from the tape. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Function
open scoped Classical
namespace Competing.Calendar.Assembly
open Machine
namespace Code
variable {X : Type} [Reg X]

abbrev Config (X : Type) := Analog ⊕ (X × (Analog × Analog))

def advance (f : Analog → X) (g : X → X) (o : X → Analog × Analog) : Config X → Config X :=
  Sum.elim (fun x => .inr (f x,o (f x))) (fun y => .inr (g y.1,o (g y.1)))

theorem simple {f : Analog → X} {g : X → X} {o : X → Analog × Analog}
    (hf : Simple f) (hg : Simple g) (ho : Simple o) : Simple (advance f g o) :=
  (hf.pair (ho.comp hf)).inr.sum
    ((hg.comp Simple.fst).pair (ho.comp (hg.comp Simple.fst))).inr

def entry (X : Type) [Reg X] : Machine.Port (Config X) → Source :=
  Sum.elim (fun _ => .cold) (Sum.elim (fun _ => .tape) (fun _ => .blank))

def location (X : Type) [Reg X] (a : Bool) : Machine.Port (Config X) :=
  Sum.inr (.inr (.inr (if a then .inr () else .inl ())))

def output (w : Analog × Analog) (a : Bool) := if a then w.2.val else w.1.val

theorem compilation {f : Analog → X} {g : X → X} {o : X → Analog × Analog}
    (hf : Simple f) (hg : Simple g) (ho : Simple o) :
    ∃ S : Spec (Machine.Port (Config X)), ∀ x j a,
      S.contents x (j+1) (S.out a) = output (o (g^[j] (f x))) a := by
  choose e he using simple hf hg ho
  let S : Spec (Machine.Port (Config X)) := ⟨e,entry X,location X⟩
  have hs (x) : S.seed x = code (Sum.inl x : Config X) := by
    funext i
    rcases i with (_|_|_) <;> rfl
  have ht (x : Config X) : S.compute (code x) = code (advance f g o x) := funext (fun i => he i x)
  have hc (x j) : S.contents x (j+1) =
      code (Sum.inr (g^[j] (f x),o (g^[j] (f x))) : Config X) := by
    unfold Spec.contents
    induction j with
    | zero => rw [iterate_one,hs,ht];rfl
    | succ j ih =>
      rw [iterate_succ_apply',ih,ht,iterate_succ_apply']
      rfl
  refine ⟨S,fun x j a => ?_⟩
  rw [hc]
  cases a <;> rfl

end Code

def Accurate {I : Type} (S : Spec I) := ∀ x j a,
    S.contents x (j+1) (S.out a) = Code.output (Timed.view x j) a

theorem assemble : ∃ (I : Type) (_ : Fintype I) (S : Spec I), Accurate S := by
  obtain ⟨s,hs⟩ := Code.compilation Timed.initial_simple Timed.step_simple Timed.observe_simple
  exact ⟨_,inferInstance,s,hs⟩

end Competing.Calendar.Assembly
