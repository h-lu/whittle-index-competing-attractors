module
public import Solutions.Algorithms.ExactReal
public import Solutions.Recurrence.Metric

/-! Primitive recursive vector operations on the rational part of the fluid model. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset
open scoped Classical
namespace Competing.Alg
variable {X Y U W : Type} [Primcodable U] [Primcodable W] {u : X → U} {v : Y → W}
  {d : X → ℕ} {x y : ∀ p, V (d p)} {q : X → ℝ} {i : ∀ p, State (d p)}
  {A : ∀ p, RationalArm (d p)}

def VR (u : X → U) {d : X → ℕ} (x : ∀ p, V (d p)) : Prop :=
  PR u d ∧ ExactOver u (I := fun p => Fin (d p)) (fun _ => Fin.val) (fun p i => x p i)

theorem PR.vr {a : ∀ p, QVec (d p)} (hd : PR u d) (ha : PR u (fun p => vecCode (a p))) :
    VR u (fun p => realVec (a p)) := by
  refine ⟨hd,?_⟩
  intro Y W _ v r i hr hi
  exact ((ha.sub r hr).vecEntry hi).qr

namespace VR

theorem sub (hx : VR u x) (r : Y → X) (hr : PR v (fun p => u (r p))) :
    VR v (fun p => x (r p)) := by
  refine ⟨hx.1.sub r hr,?_⟩
  intro Z T _ w s i hs hi
  exact hx.2 (r ∘ s) i (hr.sub s hs) hi

theorem get (hx : VR u x) (hi : PR u (fun p => (i p).val)) :
    QR u (fun p => x p (i p)) := hx.2 id i (PR.input u) hi

theorem tv (hx : VR u x) (hy : VR u y) :
    QR u (fun p => Competing.tv (x p) (y p)) := by
  unfold Competing.tv
  apply QR.div _ QR.two
  apply hx.1.enumFin.sumR
  intro Y W _ v r i hr hi
  exact ((hx.2 r i hr hi).minus (hy.2 r i hr hi)).abs

theorem eq (hx : VR u x) (hy : VR u y) : Test u (fun p => x p = y p) :=
  ((hx.tv hy).eq QR.zero).congr fun _ => tv_zero

theorem valid (hx : VR u x) : Test u (fun p => simplex (x p)) := by
  unfold simplex mass
  refine Test.and ?_ (QR.eq ?_ QR.one)
  · apply hx.1.enumFin.all
    intro Y W _ v r i hr hi
    exact QR.zero.le (hx.2 r i hr hi)
  · exact hx.1.enumFin.sumR hx.2

theorem before (hx : VR u x) (hi : PR u (fun p => (i p).val)) :
    QR u (fun p => Competing.before (x p) (i p)) := by
  have hh : QR u (fun p => ∑ j : State (d p), if j.val < (i p).val then x p j else 0) := by
    apply hx.1.enumFin.sumR
    intro Y W _ v r j hr hj
    exact QR.ite (hj.nlt (hi.sub r hr)) (hx.2 r j hr hj) QR.zero
  refine hh.congr fun p => ?_
  rw [← sum_filter,Competing.before]
  exact sum_congr (by ext; simp) fun _ _ => rfl

theorem through (hx : VR u x) (hi : PR u (fun p => (i p).val)) :
    QR u (fun p => Competing.through (x p) (i p)) :=
  ((hx.before hi).add (hx.get hi)).congr fun _ => (through_eq ..).symm

theorem alloc (hx : VR u x) (hq : QR u q) (hi : PR u (fun p => (i p).val)) :
    QR u (fun p => Arm.allocation (q p) (x p) (i p)) :=
  (hx.get hi).min ((hq.minus (hx.before hi)).max QR.zero)

theorem occupation (hx : VR u x) (hq : QR u q) (hi : PR u (fun p => (i p).val))
    {a : X → Bool} (ha : PR u a) : QR u (fun p => z (q p) (x p) (i p) (a p)) :=
  QR.ite (ha.eq (PR.const true)) (hx.alloc hq hi) ((hx.get hi).minus (hx.alloc hq hi))

theorem fluid (hx : VR u x) (hq : QR u q) (ha : PR u (fun p => (A p).code)) :
    VR u (fun p => (A p).real.fluid (q p) (x p)) := by
  refine ⟨hx.1,?_⟩
  intro Y W _ v r j hr hj
  simp only [Arm.fluid_apply]
  apply (hx.1.sub r hr).enumFin.sumR
  intro Z T _ w s i hs hi
  apply (enumBool w).sumR
  intro H B _ z t a ht hb
  have h := (hr.sub s hs).sub t ht
  have hi' := hi.sub t ht
  have hj' := (hj.sub s hs).sub t ht
  let g := r ∘ s ∘ t
  have hz := (hx.sub g h).occupation (hq.sub g h) hi' hb
  exact hz.mul ((ha.sub g h).transition hb hi' hj').qr

theorem reward (hx : VR u x) (hq : QR u q) (ha : PR u (fun p => (A p).code)) :
    QR u (fun p => (A p).real.priorityReward (q p) (x p)) := by
  simp only [← Support.priority_payoff]
  apply hx.1.enumFin.sumR
  intro Y W _ v r i hr hi
  apply (enumBool v).sumR
  intro Z T _ w s a hs hb
  have h := hr.sub s hs
  have hi' := hi.sub s hs
  have hz := (hx.sub (r ∘ s) h).occupation (hq.sub (r ∘ s) h) hi' hb
  exact hz.mul ((ha.sub (r ∘ s) h).reward hb hi').qr

end VR

theorem PR.flowL (hd : PR u d) : PR u (fun p => Competing.flowL (d p)) :=
  ((((PR.const 2).nmul hd).nmul (hd.nadd (PR.const 2))).nmul hd).nadd (PR.const 1)

end Competing.Alg
