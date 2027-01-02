module
public import Solutions.Finite

/-! Rationality via a linear retraction. Apply it only to real linear
equalities with rational coefficients. Order and positivity are recovered
by uniqueness, never by applying the retraction to an inequality. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset
namespace Competing

theorem rat_retraction : ∃ L : ℝ →ₗ[ℚ] ℚ, ∀ a : ℚ, L (a : ℝ) = a := by
  obtain ⟨L,hL⟩ := (Algebra.linearMap ℚ ℝ).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (FaithfulSMul.algebraMap_injective ℚ ℝ))
  exact ⟨L,fun a => LinearMap.congr_fun hL a⟩

theorem rat_retract_mul (L : ℝ →ₗ[ℚ] ℚ) (a : ℚ) (b : ℝ) :
    L ((a : ℝ) * b) = a * L b := by
  rw [← Rat.smul_def, map_smul, smul_eq_mul]

namespace FinChain
variable {X : Type*} [Fintype X] [DecidableEq X] {Q : FinChain X}

def RationalRows (Q : FinChain X) : Prop := ∀ i j, ∃ p : ℚ, Q.P i j = p

theorem RationalRows.poisson (h : Q.RationalRows) (hQ : Q.Positive) (r : X → ℚ) (x : X) :
    ∃ (c : ℚ) (g : X → ℚ), g x = 0 ∧
      ∀ i, (c : ℝ) + g i = (r i : ℝ) + Q.T (fun j => (g j : ℝ)) i := by
  obtain ⟨L,hL⟩ := rat_retraction
  obtain ⟨c,v,hx,hv⟩ := hQ.poisson (fun i => (r i : ℝ)) x
  refine ⟨L c,fun j => L (v j),by simp [hx],fun i => ?_⟩
  have he := congrArg L (hv i)
  simp only [map_add,hL,apply,map_sum] at he
  rw [← Rat.cast_add,he,Rat.cast_add,apply,Rat.cast_sum]
  refine congrArg _ (sum_congr rfl fun j _ => ?_)
  obtain ⟨p,hp⟩ := h i j
  rw [hp,rat_retract_mul,Rat.cast_mul]

theorem RationalRows.balanced (h : Q.RationalRows) (hQ : Q.Positive)
    {p : X → ℝ} (hp : Q.Balanced p) (i : X) : ∃ a : ℚ, p i = a := by
  obtain ⟨c,g,_,hg⟩ := h.poisson hQ (fun j => if j = i then 1 else 0) i
  refine ⟨c,?_⟩
  simpa [apply_ite (Nat.cast : ℕ → ℝ), apply_ite (Rat.cast : ℚ → ℝ),mul_ite] using hp.gain (r := fun j => ((if j = i then 1 else 0 : ℚ) : ℝ))
    (h := fun j => (g j : ℝ)) hg

end FinChain

variable {d : ℕ} {A : RationalArm d}

theorem RationalArm.rows (A : RationalArm d) (hD : A.real.Stochastic) (f : Rule d) :
    (Arm.single hD f).RationalRows := fun i j => ⟨A.transition (f i) i j,rfl⟩

theorem RationalArm.good.rat_station (h : A.good) (f : Rule d) (i : State d) :
    ∃ p : ℚ, A.real.station f i = p :=
  (A.rows h.1 f).balanced (h.standard.2.1.positive h.1 f)
    (Arm.station_balanced h.1 h.standard.2.1 f) i

theorem RationalArm.good.rat_occ (h : A.good) (f : Rule d) (i : State d) (a : Bool) :
    ∃ p : ℚ, A.real.ruleOcc f i a = p := by
  unfold Arm.ruleOcc
  split
  · exact h.rat_station f i
  · exact ⟨0,Rat.cast_zero.symm⟩

theorem RationalArm.good.rat_usage (h : A.good) (f : Rule d) :
    ∃ p : ℚ, A.real.usage f = p := by
  choose p hp using fun i => h.rat_occ f i true
  exact ⟨∑ i, p i,by simp only [Arm.usage,hp,Rat.cast_sum]⟩

end Competing
