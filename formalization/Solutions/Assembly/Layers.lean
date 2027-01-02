module
public import Solutions.Assembly.Scaled

/-! Parallel evaluation, with unequal expression depths padded
by delays at the leaves. Each intermediate layer has the same
finite set of expression labels. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Function
open scoped Classical
namespace Competing.Calendar.Assembly
open Machine
variable {I : Type} {v u p a b : ℝ}
namespace Form

def depth : Form I → ℕ
  | input _ => 0
  | op _ x _ y _ z => max x.depth (max y.depth z.depth) + 1

def base (r : Slot I → ℝ) : Form I → ℝ
  | input i => r i
  | op .. => 0

def pre (w : Form I → ℝ) : Form I → ℝ
  | input i => w (input i)
  | op a x b y c z => a*w x + b*w y + c*w z

def cascade (p : ℝ) (r : Slot I → ℝ) : ℕ → Form I → ℝ
  | 0 => base r
  | k+1 => fun e => gate p (pre (cascade p r k) e)

theorem cascade_entry {r : Slot I → ℝ} (hr : ∀ i, U (r i)) (i) (k) :
    cascade 1 r k (input i) = r i := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [cascade,pre];rw [ih,gate_one,(hr i).read]

theorem cascade_exact {r : Slot I → ℝ} (hr : ∀ i, U (r i)) {k} (e : Form I)
    (he : e.depth ≤ k) : cascade 1 r k e = eval 1 r e := by
  induction e generalizing k with
  | input i => exact cascade_entry hr i k
  | op c x d y b z hx hy hz =>
    rw [depth] at he
    cases k with
    | zero => omega
    | succ k =>
      simp only [cascade,pre];rw [hx (by omega),hy (by omega),hz (by omega),eval]

theorem cascade_bound {r : Slot I → ℝ} (hp : p ≤ 1) (hr : ∀ i, U (r i)) (i) (k) :
    cascade p r k (input i) ≤ r i := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    simp only [cascade,pre]
    exact (read_mono (show cascade p r k (input i)+p-1 ≤ r i by linarith)).trans_eq (hr i).read

theorem cascade_zero {r : Slot I → ℝ} (hp : p ≤ 1) {i} (hi : r i = 0) (k) :
    cascade p r k (input i) = 0 := by
  induction k with
  | zero => exact hi
  | succ k ih => simp only [cascade,pre];rw [ih,gate_off hp le_rfl]

theorem cascade_silent {r : Slot I → ℝ} (hp : p ≤ 1) (hs : r .scale = 0)
    (e : Form I) (k) : cascade p r (k+2) (cap e) = 0 := by
  simp only [cap,sub,pass,cascade,pre,cascade_zero hp hs,Rat.cast_one,Rat.cast_zero,
    one_mul,zero_mul,mul_zero,add_zero,Rat.cast_neg,neg_one_mul,add_neg_cancel]
  exact gate_off hp le_rfl

theorem cascade_dark (hp : p ≤ 1) (k) (e : Form I) :
    cascade p (fun _ => 0) k e = 0 := by
  induction k generalizing e with
  | zero => cases e <;> rfl
  | succ k ih =>
    rw [cascade];apply gate_off hp
    cases e <;> simp [pre,ih]

def tree : Form I → Finset (Form I)
  | input i => {input i}
  | op c x d y b z => insert (op c x d y b z) (tree x ∪ tree y ∪ tree z)

theorem self (e : Form I) : e ∈ e.tree := by cases e <;> simp [tree]

theorem down {x y : Form I} (h : x ∈ tree y) : x.tree ⊆ y.tree := by
  induction y with
  | input i => simp only [tree,mem_singleton] at h;rw [h]
  | op a l b m c r hl hm hr =>
    rw [tree,mem_insert,mem_union,mem_union] at h
    rcases h with rfl|((h|h)|h)
    · exact Subset.rfl
    · exact (hl h).trans (by intro e he;simp [tree,he])
    · exact (hm h).trans (by intro e he;simp [tree,he])
    · exact (hr h).trans (by intro e he;simp [tree,he])

end Form
end Competing.Calendar.Assembly
