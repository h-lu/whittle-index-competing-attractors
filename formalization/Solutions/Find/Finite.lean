module
public import Solutions.Find.Band
public import Solutions.Atlas.Iterate

/-! Compiling fixed finite arrays into primitive recursive tests.
All rational entries may depend on the varying search input. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset
open scoped Classical
namespace Competing
open Alg
variable {X U : Type} [Primcodable U] {u : X → U}
namespace Alg

variable {J : Type} {d : ℕ} {a : X → ℚ} {b : X → ℝ}

theorem PR.fsum (s : Finset J) {f : X → J → ℚ} (h : ∀ j, PR u (fun x => f x j)) :
    PR u (fun x => ∑ j ∈ s, f x j) := by
  induction s using Finset.induction with
  | empty => simpa using (PR.const (u := u) (0:ℚ))
  | @insert i s hi ih =>
    simp only [sum_insert hi];exact (h i).add ih

theorem PR.nprod (s : Finset J) {f : X → J → ℕ} (h : ∀ j, PR u (fun x => f x j)) :
    PR u (fun x => ∏ j ∈ s, f x j) := by
  induction s using Finset.induction with
  | empty => simpa using (PR.const (u := u) (1:ℕ))
  | @insert i s hi ih =>
    simp only [prod_insert hi];exact (h i).nmul ih

theorem QR.fsum (s : Finset J) {f : X → J → ℝ} (h : ∀ j, QR u (fun x => f x j)) :
    QR u (fun x => ∑ j ∈ s, f x j) := by
  induction s using Finset.induction with
  | empty => simpa using (QR.zero (u := u))
  | @insert i s hi ih =>
    simp only [sum_insert hi];exact (h i).add ih

theorem Test.fixed (p : Prop) : Test u (fun _ => p) := by
  by_cases h : p
  · exact ((PR.const (0:ℕ)).eq (.const 0)).congr fun _ => by simp [h]
  exact ((PR.const (0:ℕ)).eq (.const 1)).congr fun _ => by simp [h]

theorem Test.finite [Fintype J] {f : X → J → Prop} (h : ∀ j, Test u (fun x => f x j)) :
    Test u (fun x => ∀ j, f x j) := by
  suffices ∀ s : Finset J, Test u (fun x => ∀ j ∈ s, f x j) by simpa using this univ
  intro s
  induction s using Finset.induction with
  | empty => simpa using (Test.fixed (u := u) True)
  | @insert i s _ ih =>
    simp only [forall_mem_insert];exact (h i).and ih

theorem PR.pow (h : PR u a) (n : ℕ) : PR u (fun x => a x^n) := by
  induction n with
  | zero => simp only [pow_zero];exact PR.const _
  | succ n ih => simp only [pow_succ];exact ih.mul h

theorem PR.qpow (h : PR u a) {n : X → ℕ} (hn : PR u n) :
    PR u (fun x => a x^n x) := by
  refine hn.iteration (f := fun x j => a x^j) (h.pow 0) ?_
  simp only [pow_succ]
  exact (PR.input _).snd.snd.mul (h.sub Prod.fst (PR.input _).fst)

theorem PR.qabs (h : PR u a) : PR u (fun x => |a x|) := h.map absQ
theorem PR.qmax {b : X → ℚ} (h : PR u a) (hb : PR u b) :
    PR u (fun x => max (a x) (b x)) := h.bin hb maxQ

theorem PR.fixedList {B : Type} [Primcodable B] {f : X → Fin d → B}
    (h : ∀ j, PR u (fun x => f x j)) : PR u (fun x => List.ofFn (f x)) := by
  induction d with
  | zero => simp only [List.ofFn_zero];exact PR.const _
  | succ n ih =>
    simp only [List.ofFn_succ]
    exact (h 0).cons (ih (f := fun x i => f x i.succ) (fun i => h i.succ))

theorem PR.fixedVec {f : X → QVec d} (h : ∀ j, PR u (fun x => f x j)) :
    PR u (fun x => vecCode (f x)) := PR.fixedList fun j => (h j).qname

theorem VR.fixed {f : X → V d} (h : ∀ j, QR u (fun x => f x j)) : VR u f := by
  refine VR.restore (PR.const d) (PR.fixedVec fun i => (h i).coded) ?_
  intro x
  ext i
  exact (h i).recover x

theorem PR.fixedArm {D : X → RationalArm d}
    (hp : ∀ a i j, PR u (fun x => (D x).transition a i j))
    (hr : ∀ a i, PR u (fun x => (D x).reward a i)) : PR u (fun x => (D x).code) := by
  have h (a) := (PR.fixedList fun i => PR.fixedVec (hp a i)).pair (PR.fixedVec (hr a))
  exact ((PR.const d).pair ((h false).cons ((h true).cons (PR.const [])))).enc

end Alg
end Competing
