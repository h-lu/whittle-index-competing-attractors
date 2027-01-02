module
public import Solutions.Colony.Draw

/-! Projection to the future observations of a fixed residue. At every
unaltered label the higher-quota experiment has no larger visible bit. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Function
open scoped Classical
namespace Competing

open Memory Memory.Node
namespace Colony
variable {m p N K L t u : ℕ}

variable {R : ℕ → Prop} {x y : Node m p}

def watched (R : ℕ → Prop) (t : ℕ) (k l : Age p) :=
  k ≤ l ∧ R (t+(l.val-k.val))

inductive Watch (R : ℕ → Prop) (t : ℕ) : Node m p → Node m p → Prop
  | eq (x : Node m p) : Watch R t x x
  | words (a b : Bool) (u v : Word p) (k : Age p)
      (h : ∀ l, watched R t k l → v l = true → u l = true) :
      Watch R t (slot a u k) (slot b v k)

namespace Watch
variable (h : Watch R t x y)
include h

theorem visible (ht : R t) (he : above y = true) : above x = true := by
  cases h with
  | eq _ => exact he
  | words a b u v k hl => exact hl k ⟨le_rfl,by simpa using ht⟩ he

theorem match_ctrl (i) : y = ctrl i ↔ x = ctrl i := by
  cases h <;> simp

theorem lane_eq : lane x ↔ lane y := by
  simp only [lane_iff,h.match_ctrl]

theorem ranked (ht : R t) {z : Node m p} (hz : lane z) :
    num y < num z → num x < num z := by
  intro hy
  by_cases hn : lane y
  · rcases lane_iff.mp hn with h'|h' <;> rw [((h.match_ctrl _).mp h'),← h'] <;> exact hy
  have hv : above y = true := (above_iff y).mpr (le_of_not_gt fun hl => hn ⟨hl,hy.le.trans hz.2⟩)
  exact ((above_iff x).mp (h.visible ht hv)).trans_lt hz.1

theorem move {P : Plan m p} (e : Draw m p) {a b : Bool}
    (hg : ∀ i, x = ctrl i → ∀ l : Age p, R (t+(l.val+1)) →
      issue P e i b l = true → issue P e i a l = true) :
    Watch R (t+1) (tick P e a x) (tick P e b y) := by
  unfold tick
  cases e.1.dest
  · simp only [Option.getD]
    cases h with
    | eq x =>
      cases x with
      | ctrl i =>
        refine words _ _ _ _ _ fun l hl => hg i rfl l ?_
        have hu := hl.2
        rwa [show t+1+(l.val-(0:Age p).val) = t+(l.val+1) by simp;omega] at hu
      | pool _ => exact eq _
      | spare => exact eq _
      | slot _ _ _ => exact eq _
    | words a b u v k hl =>
      rw [fresh,fresh]
      split
      · refine words _ _ _ _ _ fun l h => hl l ⟨?_,?_⟩
        · have := h.1;simp only [Fin.le_def] at *;omega
        have ⟨h₀,h₁⟩ := h
        simp only [Fin.le_def] at h₀
        rwa [show t+1+(l.val-(k.val+1)) = t+(l.val-k.val) by omega] at h₁
      exact eq _
  exact eq _

end Watch

end Colony
end Competing
