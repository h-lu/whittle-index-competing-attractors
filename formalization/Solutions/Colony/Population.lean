module
public import Solutions.Colony.Kernel
public import Solutions.Colony.Run
public import Solutions.Passage.Hitting

/-! The product draw from every labelled state pushes forward to exactly
the audited Whittle transition on counts. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Function
open scoped Classical
namespace Competing

open Memory Memory.Node
namespace Colony
variable {m p N K L t u : ℕ}

variable {P : Plan m p} (h : P.Admissible)

def day (N : ℕ) := Chance.batch fun _ : Fin N => source h

def next (x : Row m p N) (a : Fin N → Bool) := Chance.batch fun i => kernel h (a i) (x i)

theorem realize (x : Row m p N) (a : Fin N → Bool) :
    (day h N).map (fun z => advance P z x a) = next h x a := by
  unfold day advance
  rw [Chance.batch_map _ (fun i e => tick P e (a i) (x i))]
  simp only [transition,next]

theorem next_pm (v : QVec (size m p)) (x y : Row m p N) (a : Fin N → Bool) :
    (next h x a).pm y = ∏ i, (P.device.arm v).real.P (a i) (num (x i)) (num (y i)) := by
  rw [next,Chance.pm_batch]
  exact prod_congr rfl fun _ _ => row h v ..

def cell (b : Budget) (x : Row m p b.N) := Cell.ofPop (num ∘ x)
def index (m p N : ℕ) : Row m p N ≃ (Fin N → State (size m p)) :=
  Equiv.arrowCongr (Equiv.refl _) num

variable (v : QVec (size m p)) (b : Budget)
theorem pop (x y : Row m p b.N) :
    (next h x (take b.K x)).pm y =
    (P.device.arm v).real.step (num ∘ x) (move b x) (num ∘ y) := by
  rw [next_pm h v,Arm.step];simp only [act_move,Function.comp_def]

theorem grid (x : Row m p b.N) (y : Cell (size m p) b) :
    ((next h x (take b.K x)).map (cell b)).pm y =
      (P.device.arm v).real.countStep (cell b x).val (wCounts b (cell b x).val) y.val := by
  change _ = (P.device.arm v).real.countStep (counts (num ∘ x)) (wCounts b (counts (num ∘ x))) y.val
  rw [← quotas,← Arm.count_image,Chance.pm,Chance.E_map,Chance.expand]
  refine Fintype.sum_equiv (index m p b.N) _ _ (fun z => ?_)
  rw [pop h v]
  change _ = if counts (num ∘ z) = y.val then _ else _
  have hi : cell b z = y ↔ counts (num ∘ z) = y.val := Subtype.ext_iff
  split_ifs <;> simp_all only [mul_zero,mul_one,iff_true,iff_false]
  all_goals solve | rfl | contradiction

theorem exact_rule (hd : (P.device.arm v).real.Stochastic)
    (x : Row m p b.N) (f : Cell (size m p) b → ℝ) :
    (day h b.N).E (fun z => f (cell b (advance P z x (take b.K x)))) =
      (Arm.wChain hd b).T f (cell b x) := by
  change (((day h b.N).map (fun z => advance P z x (take b.K x))).map (cell b)).E f = _
  rw [realize,Chance.expand]
  exact sum_congr rfl fun y _ => congrArg (· * f y) (grid h v b x y)

end Colony
end Competing
