module
public import Solutions.Assembly.Layout

/-! Exact feedback equation at constant power. The controller's
event and tape ports may vary with time. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Function
open scoped Classical
namespace Competing.Calendar.Assembly
open Machine
variable {I : Type} {v u p a b : ℝ}
namespace Spec
open Wire Line
variable [Fintype I] {S : Spec I} {z : S.Trace} {d t : ℕ → ℝ} {k l : ℕ}
abbrev Stream (S : Spec I) (z : S.Trace) (p : ℝ) (d t : ℕ → ℝ) :=
  S.Law z (fun _ => p) d t

def linkValue (S : Spec I) (v : Wire S → ℝ) (k : ℕ) (e : Form I) :=
  eval v 0 0 (S.link k e)

theorem link_free (v : Wire S → ℝ) (a b : ℝ) (k) (e) :
    eval v a b (S.link k e) = S.linkValue v k e := by
  unfold linkValue
  cases k with
  | zero => cases e <;> simp [link]
  | succ k => rw [link];split <;> simp

theorem eval_pre (v : Wire S → ℝ) (a b : ℝ) (k) (e) :
    eval v a b (S.evaluate k e) = Form.pre (S.linkValue v k) e := by
  cases e <;> simp [Form.pre,evaluate,link_free]

omit [Fintype I] in
theorem pre_congr {g f : Form I → ℝ} (e : Form I) (h : ∀ x ∈ e.tree, g x = f x) :
    Form.pre g e = Form.pre f e := by
  cases e with
  | input i => exact h _ (Form.self _)
  | op a x b y c z =>
    rw [Form.pre,Form.pre,h x (by simp [Form.tree,Form.self]),
      h y (by simp [Form.tree,Form.self]),h z (by simp [Form.tree,Form.self])]

theorem link_succ (v : Wire S → ℝ) (hk : k < S.depth) {e} (he : e ∈ S.library) :
    S.linkValue v (k+1) e = v (layer ⟨k,hk⟩ ⟨e,he⟩) := by
  simp [linkValue,link,hk,he]

namespace Stream
variable (H : S.Stream z p d t)
include H

theorem through (k) (hl : l ≤ S.depth) {e} (he : e ∈ S.library) :
    S.linkValue (z (k+l)) l e = Form.cascade p (S.sourceAt z k) l e := by
  induction l generalizing e with
  | zero => cases e <;> simp [linkValue,link,sourceAt,Form.cascade,Form.base]
  | succ l ih =>
    rw [link_succ _ hl he,← add_assoc,H,row,eval_pre]
    simp only [Form.cascade]
    congr 1
    exact pre_congr e fun x hx => ih (by omega) (S.sub he hx)

theorem feedback (k) (i) :
    z (k+S.cycles) (bank i) =
      gate p (Form.cascade p (S.sourceAt z k) S.depth (S.root i)/2 +
        eval (z (k+S.depth)) (d (k+S.depth)) (t (k+S.depth)) (S.sourceRow i)) := by
  rw [cycles,← add_assoc,H,row,at_add,at_smul,link_free,H.through _ le_rfl (S.has i)]
  push_cast;congr 1;ring

theorem initialized (hz : ∀ i, z 0 i = 0) (hp : p ≤ 1)
    (hk : k ≤ l) (hl : l ≤ S.depth) {e} (he : e ∈ S.library) :
    S.linkValue (z k) l e = 0 := by
  induction l generalizing k e with
  | zero =>
    rw [show k = 0 by omega]
    cases e <;> simp [linkValue,link,hz]
  | succ l ih =>
    rw [link_succ _ hl he]
    cases k with
    | zero => exact hz _
    | succ k =>
      rw [H,row,eval_pre,pre_congr (f := fun _ => 0) e
        (fun x hx => ih (by omega) (by omega) (S.sub he hx))]
      apply gate_off hp
      cases e <;> simp [Form.pre]

theorem early (hz : ∀ i, z 0 i = 0) (hp : p ≤ 1) (hk : k ≤ S.depth) (i) :
    z (k+1) (bank i) = gate p (eval (z k) (d k) (t k) (S.sourceRow i)) := by
  rw [H,row,at_add,at_smul,link_free,H.initialized hz hp hk le_rfl (S.has i),mul_zero,zero_add]

end Stream
end Spec
end Competing.Calendar.Assembly
