module
public import Solutions.Pricing.Knots

/-! Rational reward realization. The finite response rows are differences
of occupation masses and are supported on action-independent states. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset
open scoped Classical
namespace Competing.Pricing
variable {d : ℕ}

structure Design (d : ℕ) where
  P : Bool → State d → State d → ℚ
  θ : State d → State d → ℚ
  ν : State d → ℚ

namespace Design
variable (A : Design d)

def v (j : State d) : ℝ := A.ν j
def t (i j : State d) : ℝ := A.θ i j

def arm : RationalArm d where
  transition := A.P
  reward a i := if a then A.ν i - ∑ j, A.θ i j * max (A.ν j - A.ν i) 0 else 0

abbrev D := A.arm.real

theorem passive (i) : A.D.r false i = 0 := by simp [D,arm,RationalArm.real]
theorem active (i) : A.D.r true i = price (A.t i) A.v (A.v i) := by
  simp [D,arm,RationalArm.real,price,t,v]

def inert (i : State d) : Prop :=
  (∀ j, A.P true i j = A.P false i j) ∧ (∀ j, A.θ i j = 0)

theorem inert_reward {A : Design d} {i : State d} (h : A.inert i) :
    A.D.r true i = A.v i := by simp [active,price,t,h.2]

structure Valid : Prop where
  dim : 0 < d
  pos : ∀ a i j, 0 < A.P a i j
  total : ∀ a i, ∑ j, A.P a i j = 1
  zero : ∀ i, ∑ j, A.θ i j = 0
  shift : ∀ i j, A.P true i j - A.P false i j =
    A.θ i j - ∑ k, A.θ i k * A.P false k j
  memory : ∀ i j, A.θ i j ≠ 0 → A.inert j
  cuts : ∀ i s, Prefix s → 0 < 1 + ∑ j ∈ s, A.θ i j
  order : StrictAnti A.ν

namespace Valid
variable {A} (h : A.Valid)
include h

theorem stoch : A.D.Stochastic := by
  refine ⟨h.dim,fun i u => ⟨fun j => Rat.cast_nonneg.mpr (h.pos u i j).le,?_⟩⟩
  change ∑ j, (A.P u i j : ℝ) = 1
  rw [← Rat.cast_sum,h.total,Rat.cast_one]

theorem recurs : A.D.Recurrent := by
  intro f
  refine ⟨1,one_pos,fun i j => ?_⟩
  rw [pow_one]
  exact Rat.cast_pos.mpr (h.pos (f i) i j)

theorem sum (i) : ∑ j, A.t i j = 0 := by simp [t,← Rat.cast_sum,h.zero]

theorem diff (i j) :
    A.D.P true i j - A.D.P false i j = A.t i j - ∑ k, A.t i k * A.D.P false k j := by
  have he := congrArg Rat.cast (α := ℚ) (β := ℝ) (h.shift i j)
  push_cast at he
  exact he

theorem strict : StrictAnti A.v := fun _ _ h' => Rat.cast_lt.mpr (h.order h')

theorem increment (i) : Increments (A.t i) := by
  intro s hs
  unfold t
  exact_mod_cast h.cuts i s hs

theorem mono (i) : StrictMono (price (A.t i) A.v) := price_mono (h.increment i) h.strict

theorem dot_diff (i) (w : V d) :
    dot (A.D.row i true) w - dot (A.D.row i false) w =
      ∑ k, A.t i k * (w k - dot (A.D.row k false) w) := by
  simp only [dot,Arm.row_apply,← sum_sub_distrib,← sub_mul,h.diff]
  simp only [sub_mul,sum_mul,mul_sub,sum_sub_distrib,mul_sum,mul_assoc]
  rw [sum_comm (f := fun j k => A.t i k * (A.D.P false k j * w j))]

theorem memory_value (x : ℝ) {i j} (ht : A.θ i j ≠ 0) :
    (A.D.gh x).2 j - dot (A.D.row j false) (A.D.gh x).2 =
      max (A.v j - x) 0 - (A.D.gh x).1 := by
  have hu := h.memory i j ht
  have hr : A.D.row j true = A.D.row j false := by
    ext k
    exact congrArg (fun q : ℚ => (q:ℝ)) (hu.1 k)
  have he := (Arm.gh_bellman h.stoch h.recurs x).2 j
  rw [Arm.charged,Arm.charged,hr,A.passive,inert_reward hu] at he
  simp only [bit,Bool.false_eq_true,↓reduceIte,mul_zero,mul_one,sub_zero,zero_add] at he
  rw [max_comm,show ∀ a b : ℝ, max (a+b) b = max a 0 + b by
    intro a b;rw [← max_add_add_right,zero_add]] at he
  linarith

theorem advantage (x : ℝ) (i) :
    A.D.charged x (A.D.gh x).2 i true - A.D.charged x (A.D.gh x).2 i false =
      price (A.t i) A.v (A.v i) - price (A.t i) A.v x := by
  have he := h.dot_diff i (A.D.gh x).2
  have hh (j) : A.t i j * ((A.D.gh x).2 j - dot (A.D.row j false) (A.D.gh x).2) =
      A.t i j * (max (A.v j - x) 0 - (A.D.gh x).1) := by
    by_cases hu : A.θ i j = 0
    · simp [t,hu]
    rw [h.memory_value x hu]
  simp only [hh,mul_sub,sum_sub_distrib,← sum_mul,h.sum,zero_mul,sub_zero] at he
  simp only [Arm.charged,A.active,A.passive,bit,Bool.false_eq_true,↓reduceIte,mul_zero,
    mul_one,sub_zero,zero_add]
  unfold price
  linarith

end Valid
end Design
end Competing.Pricing
