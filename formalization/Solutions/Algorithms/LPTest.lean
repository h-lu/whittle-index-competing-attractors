module
public import Solutions.Algorithms.LPWitness

/-! Primitive recursive checks for each row, both columns, flow balance,
unit mass, exact active fraction and objective. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset
open scoped Classical
namespace Competing.Alg
variable {d : ℕ}

def feasibleQ (A : RationalArm d) (q : ℚ) (z : OccupationQ d) : Prop :=
  (∀ i a, 0 ≤ z i a) ∧
  (∀ j, ∑ a, z j a = ∑ i, ∑ a, z i a * A.transition a i j) ∧
  (∑ i, ∑ a, z i a) = 1 ∧ (∑ i, z i true) = q

theorem feasible_cast (A : RationalArm d) (q : ℚ) (z : OccupationQ d) :
    feasibleQ A q z ↔ A.real.feasibleLP q (realOcc z) := by
  unfold feasibleQ Arm.feasibleLP RationalArm.real realOcc
  push_cast
  norm_cast

def primal (d : ℕ) (l : List ℚ) : OccupationQ d :=
  fun i a => lookup (fun p : State d × Bool => (p.1.val,p.2)) l (i,a)

theorem primal_exists (z : OccupationQ d) : ∃ l : List ℚ, primal d l = z := by
  have hi : Function.Injective (fun p : State d × Bool => (p.1.val,p.2)) := by
    intro x y he
    exact Prod.ext (Fin.ext (congrArg Prod.fst he)) (Prod.mk.inj he).2
  obtain ⟨l,hl⟩ := represent hi (fun p => z p.1 p.2)
  exact ⟨l,funext fun i => funext fun a => congrFun hl (i,a)⟩

namespace PR
variable {X U : Type} [Primcodable U] {u : X → U} {n : X → ℕ} {l : X → List ℚ}
  {A : ∀ x, RationalArm (n x)} {q : X → ℚ}

theorem entry (hl : PR u l) {i : ∀ x, State (n x)} {a : X → Bool}
    (hi : PR u (fun x => (i x).val)) (ha : PR u a) :
    PR u (fun x => primal (n x) (l x) (i x) (a x)) :=
  hl.get (hi.pair ha).enc 0

theorem payLP (ha : PR u (fun x => (A x).code)) (hl : PR u l) :
    PR u (fun x => payoffQ (A x) (primal (n x) (l x))) := by
  apply ha.dim.enumFin.sumQ
  intro Y V _ v r i hr hi
  apply (enumBool v).sumQ
  intro Z W _ w s a hs hb
  have hj := hi.sub s hs
  exact (((hl.sub r hr).sub s hs).entry hj hb).mul (((ha.sub r hr).sub s hs).reward hb hj)

theorem feasLP (ha : PR u (fun x => (A x).code)) (hq : PR u q) (hl : PR u l) :
    Test u (fun x => feasibleQ (A x) (q x) (primal (n x) (l x))) := by
  unfold feasibleQ
  refine Test.and ?_ (Test.and ?_ (Test.and ?_ ?_))
  · apply ha.dim.enumFin.all
    intro Y V _ v r i hr hi
    apply (enumBool v).all
    intro Z W _ w s a hs hb
    exact (PR.const (0:ℚ)).le (((hl.sub r hr).sub s hs).entry (hi.sub s hs) hb)
  · apply ha.dim.enumFin.all
    intro Y V _ v r j hr hj
    apply PR.eq
    · apply (enumBool v).sumQ
      intro Z W _ w s a hs hb
      exact ((hl.sub r hr).sub s hs).entry (hj.sub s hs) hb
    · apply (ha.dim.sub r hr).enumFin.sumQ
      intro Z W _ w s i hs hi
      apply (enumBool w).sumQ
      intro Z' W' _ w' t a ht hb
      have hi' := hi.sub t ht
      exact ((((hl.sub r hr).sub s hs).sub t ht).entry hi' hb).mul
        ((((ha.sub r hr).sub s hs).sub t ht).transition hb hi' ((hj.sub s hs).sub t ht))
  · apply PR.eq _ (.const _)
    apply ha.dim.enumFin.sumQ
    intro Y V _ v r i hr hi
    apply (enumBool v).sumQ
    intro Z W _ w s a hs hb
    exact ((hl.sub r hr).sub s hs).entry (hi.sub s hs) hb
  · apply PR.eq _ hq
    apply ha.dim.enumFin.sumQ
    intro Y V _ v r i hr hi
    exact (hl.sub r hr).entry hi (.const true)

end PR
end Competing.Alg
