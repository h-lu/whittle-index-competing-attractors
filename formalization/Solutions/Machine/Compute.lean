module
public import Solutions.Machine.Meter

/-! Synthesis of the integer service procedure and every stage of
the rational queue. No operation in this circuit reads a real value. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Function
namespace Competing.Calendar.Machine

variable {I J : Type} {p : Scale I} {a b : I → ℕ}
variable {X Y Z W : Type} [Reg X] [Reg Y] [Reg Z] [Reg W]
variable {x : I → X} {y : I → Y} {z : I → Z}

namespace Fast

theorem update {m : I → Meter} {z : I → Fraction} (ha : Fast p x a)
    (hm : Fast p x m) (hz : Fast p x z) (hs : Small p a)
    (hm₁ : Small p (fun i => (m i).1.1)) (hm₂ : Small p (fun i => (m i).1.2))
    (hz₁ : Small p (fun i => (z i).1)) (hz₂ : Small p (fun i => (z i).2)) :
    Fast p x (fun i => Machine.update (a i) (m i) (z i)) := by
  have hn := hm.left.left.mul ha hm₁ hs
  have hd := hm.left.right.mul ha hm₂ hs
  have hr := hm.left.right
  have h₁ := hm₁.mul hs
  have h₂ := hm₂.mul hs
  have hc := hz.left.mul hd hz₁ h₂
  have hu := hr.mul hz.right hm₂ hz₂
  have hv := hn.mul hz.right h₁ hz₂
  have hw := (hn.add hr hm₂).mul hz.right (h₁.add hm₂) hz₂
  have h₃ := (hc.add hu (hm₂.mul hz₂)).lt hv (h₁.mul hz₂)
  have h₄ := hw.lt hc (hz₁.mul h₂)
  have h := hz.right.zero.branch hm (h₃.branch (((hn.sub hr hm₂).pair hd).pair hm.right)
    (h₄.branch (((hn.add hr hm₂).pair hd).pair hm.right) (hz.pair hm.right.inc)))
  refine h.congr (fun i => ?_)
  simp only [Machine.update,decide_eq_true_eq]

theorem offered {e j : I → ℕ} (he : Fast p x e) (ha : Fast p x a) (hj : Fast p x j)
    (hs : Small p a) (hw : Small p (fun i => 2^a i)) (hu : Small p j)
    (hr : ∀ i, Ready (e i) (p i)) :
    Fast p x (fun i => Machine.offered (e i) (a i) (j i)) := by
  have h := he.output ha hs hr
  exact h.target (hs.mono fun _ => (proper ..).length)
    (hw.mono fun _ => Nat.pow_le_pow_right (by decide) (proper ..).length) hj hu

theorem meter {e : I → ℕ} (he : Fast p x e) (ha : Fast p x a)
    (hs : Small p a) (hw : Small p (fun i => work (a i))) (hr : ∀ i, Ready (e i) (p i)) :
    Fast p x (fun i => Machine.meter (e i) (a i)) := by
  let r := fun i => Machine.meter (e i)
  let q := p.during a
  refine repeatSteps r ha hs (((nat 0).pair (nat 1)).pair (nat 0)) ?_
  have hu : Fast q (entry x r) (fun u => r u.arg u.k) := previous
  have h₁ : Small q (fun u => (r u.arg u.k).1.2) :=
    hw.outer.mono fun u => (meter_bound _ _).trans (work_mono u.bound.le)
  have h₂ : Small q (fun u => (r u.arg u.k).2) :=
    hs.index.mono fun _ => meter_index ..
  have h₃ : Small q (fun u => 2^(u.k+1)) :=
    hw.outer.mono fun u => (work_two _).trans (work_mono u.bound)
  have hv := he.outer.offered index.inc hu.right hs.index.inc h₃ h₂ (fun u => hr u.arg)
  exact index.inc.update hu hv hs.index.inc (h₁.mono fun _ => meter_le ..) h₁
    (h₃.mono fun _ => (offered_bound ..).1.trans (offered_bound ..).2)
    (h₃.mono fun _ => (offered_bound ..).2)

end Fast
end Competing.Calendar.Machine
