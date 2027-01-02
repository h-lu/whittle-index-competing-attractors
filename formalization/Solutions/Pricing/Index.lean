module
public import Solutions.Pricing.Design

/-! The actual index, both optimal-action rays, and the exact slack at
zero charge for the rational construction. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset
open scoped Classical
namespace Competing
variable {d : ℕ}

theorem Arm.isBounded (D : Arm d) : D.bounded := by
  refine ⟨‖D.r‖,fun u i => ?_⟩
  rw [← Real.norm_eq_abs]
  exact (norm_le_pi_norm (D.r u) i).trans (norm_le_pi_norm D.r u)

namespace Pricing.Design
variable {A : Design d}

def factor (A : Design d) (i : State d) := 1 + ∑ j ∈ high A.v 0, A.t i j

def sides (A : Design d) : Prop :=
  ∀ i j, A.θ i j ≠ 0 → (0 < A.v j ∧ A.v i < A.v j) ∨ (A.v j ≤ 0 ∧ A.v j ≤ A.v i)

namespace Valid
variable (h : A.Valid)
include h

theorem actions (x : ℝ) (i) :
    (A.D.optimalAction x i false ↔ A.v i ≤ x) ∧
    (A.D.optimalAction x i true ↔ x ≤ A.v i) := by
  have ht := h.advantage x i
  have hv := (Arm.gh_bellman h.stoch h.recurs x).2 i
  rw [← Arm.slack_iff h.stoch h.recurs,← Arm.slack_iff h.stoch h.recurs]
  simp only [Arm.slack,sub_eq_zero,hv,max_eq_left_iff,max_eq_right_iff]
  rw [← (h.mono i).le_iff_le (a := A.v i) (b := x),← (h.mono i).le_iff_le (a := x) (b := A.v i)]
  constructor <;> constructor <;> intro <;> linarith only [ht,‹_ ≤ _›]

theorem index (i) : A.D.index i = A.v i :=
  (Arm.passive_least h.stoch h.recurs i).unique
    ⟨(h.actions _ i).1.mpr le_rfl,fun x hx => (h.actions x i).1.mp hx⟩

theorem good : A.arm.good := by
  refine ⟨h.stoch,h.pos,fun x i => ?_,?_⟩
  · change (A.D.optimalAction x i false ↔ A.D.index i ≤ x) ∧
      (A.D.optimalAction x i true ↔ x ≤ A.D.index i)
    rw [h.index];exact h.actions x i
  change StrictAnti A.D.index
  rw [funext h.index]; exact h.strict

theorem pos_factor (i) : 0 < A.factor i := h.increment i _ (high_prefix h.strict 0)

omit h in
theorem value (hs : A.sides) (i) :
    price (A.t i) A.v (A.v i) - price (A.t i) A.v 0 = A.factor i * A.v i := by
  have hv (j) : A.t i j * max (A.v j - A.v i) 0 - A.t i j * max (A.v j - 0) 0 =
      -(if 0 < A.v j then A.t i j else 0) * A.v i := by
    by_cases hh : A.θ i j = 0
    · simp [t,hh]
    rcases hs _ _ hh with ⟨hj,hi⟩|⟨hj,hi⟩
    · rw [ite_eq_left hj,sub_zero,max_eq_left hj.le,max_eq_left (sub_nonneg.mpr hi.le)]
      ring
    rw [ite_eq_right (not_lt.mpr hj),sub_zero,max_eq_right hj,max_eq_right (sub_nonpos.mpr hi)]
    ring
  have hh := sum_congr (s₁ := univ) rfl fun j _ => hv j
  simp only [sum_sub_distrib,← sum_mul,sum_neg_distrib,← sum_filter] at hh
  unfold price factor high
  linarith

theorem slack (hs : A.sides) (i) :
    A.D.slack 0 i false = max (A.factor i * A.v i) 0 ∧
    A.D.slack 0 i true = max (-(A.factor i * A.v i)) 0 := by
  have hu := (h.advantage 0 i).trans (Valid.value hs i)
  have ht := (Arm.gh_bellman h.stoch h.recurs 0).2 i
  rw [Arm.slack,Arm.slack,ht,← hu,neg_sub]
  constructor <;> rw [← max_sub_sub_right] <;> simp [max_comm]

end Valid
end Pricing.Design
end Competing
