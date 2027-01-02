module
public import Solutions.Delay.Shift

/-! Exact step decomposition for arbitrary active masses, including
marginal cutoffs outside the controller blocks and alternative ranks. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset
open scoped Classical
namespace Competing
open Support

def Arm.driven {d : ℕ} (D : Arm d) (x : V d) (a : State d → ℝ) : V d :=
  ∑ i, ((x i-a i) • D.row i false + a i • D.row i true)

namespace Memory
open Node Mass
variable {m p : ℕ}

def place (m p : ℕ) (i : Ctrl m) : State (size m p) := num (ctrl i)

theorem place_inj (m p : ℕ) : Function.Injective (place m p) :=
  fun _ _ h => Node.ctrl.inj (num.injective h)

def opposite (x : V (size m p)) (a : State (size m p) → ℝ) (i : Ctrl m) :=
  if ref i then x (place m p i) - a (place m p i) else a (place m p i)

def usage (q : ℝ) (x : V (size m p)) := opposite x (Arm.allocation q x)
def byRank (r : State (size m p) → ℕ) (q : ℝ) (x : V (size m p)) :=
  opposite x (ranked r q x)

namespace Hardware
variable {A : Hardware m p} (v : QVec (size m p)) (x : V (size m p))
  (a : State (size m p) → ℝ)

theorem same_mem (A : Hardware m p) (i : State (size m p)) (hi : i ∉ Set.range (place m p)) j :
    (A.arm v).real.P true i j = (A.arm v).real.P false i j := by
  obtain ⟨x,rfl⟩ := num.surjective i
  obtain ⟨y,rfl⟩ := num.surjective j
  change ((A.arm v).transition true _ _ : ℝ) = ((A.arm v).transition false _ _ : ℝ)
  rw [transition,transition]
  cases x with
  | ctrl i => exact (hi ⟨i,rfl⟩).elim
  | _ => rfl

def Preset (A : Hardware m p) (x : V (size m p)) :=
  ∀ i, x (place m p i) = (A.ε:ℝ) * A.width i

theorem preset_driven (A : Hardware m p) (hx : simplex x) :
    A.Preset ((A.arm v).real.driven x a) := by
  intro i
  have he (z) (j : State (size m p)) :
      (A.arm v).real.P z j (place m p i) = (A.ε:ℝ) * A.width i := by
    obtain ⟨y,rfl⟩ := num.surjective j
    change ((A.arm v).transition z (num y) (num (ctrl i)) : ℝ) = _
    rw [transition,step_ctrl,Rat.cast_mul]
  simp only [Arm.driven,vsum_apply,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,Arm.row_apply,
    he,← add_mul,sub_add_cancel,← sum_mul,show ∑ j, x j = 1 from hx.2,one_mul]

theorem preset_fluid (A : Hardware m p) (hx : simplex x) (q : ℝ) :
    A.Preset ((A.arm v).real.fluid q x) := A.preset_driven v x _ hx

namespace Legal
variable (h : A.Legal)
include h

theorem driven :
    (A.arm v).real.driven x a = h.Q.forward x + A.impact 0 (opposite x a) := by
  ext j
  simp only [Arm.driven,impact,vsum_apply,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,Arm.row_apply,
    FinChain.forward_apply]
  rw [← sub_eq_iff_eq_add',← sum_sub_distrib]
  symm
  refine Fintype.sum_of_injective _ (place_inj m p) _ _ ?_ ?_
  · intro i hi
    rw [← h.Q_row v,A.same_mem v i hi]
    cases normal (num.symm i)
    · ring
    rw [A.same_mem v i hi];ring
  intro i
  rw [← h.Q_row v]
  simp only [place,Equiv.symm_apply_apply,normal,opposite,impulse]
  cases ref i <;> simp only [Bool.false_eq_true,↓reduceIte,PiLp.neg_apply,← A.diff v] <;> ring

theorem fluid (q : ℝ) :
    (A.arm v).real.fluid q x = h.Q.forward x + A.impact 0 (usage q x) := h.driven v x _

theorem ranked_mean (r : State (size m p) → ℕ) (q : ℝ) :
    (A.arm v).real.rankedMean r q x =
      h.Q.forward x + A.impact 0 (byRank r q x) := h.driven v x _

end Legal
end Hardware
end Memory
end Competing
