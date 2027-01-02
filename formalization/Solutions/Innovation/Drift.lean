module
public import Solutions.Innovation.Push

/-! Centering at a shifted reservoir law changes each projected innovation by exactly one scalar. Its variance is uniformly bounded. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Function
open scoped Classical
namespace Competing

open Memory Memory.Node Colony
open Empirical
namespace Innovation
variable {m p N K t u : ℕ} {P : Plan m p}

variable {b : Budget} {η : ℝ}

variable {Ω : Type} {T : ℕ} {μ : Chance Ω} {h : P.Admissible} {X : Ω → ℕ → Row m p b.N}

open Real Chance
variable {c r B : ℝ} (hc : Margin h c) (hr : |r / √b.N| ≤ c)

def jump (m p : ℕ) : V (size m p) := vec fun j =>
  (if num (pool true : Node m p) = j then 1 else 0) -
  (if num (pool false : Node m p) = j then 1 else 0)

theorem project_jump (f : Node m p → ℝ) : project f (jump m p) = increment f := by
  simp [project,jump,sub_mul,sum_sub_distrib,ite_mul,increment]

def shiftError (P : Plan m p) (b : Budget) (r : ℝ) (x y : Row m p b.N) :=
  √b.N • diff P b x y - r • jump m p

theorem drift (x y : Row m p b.N) (f : Node m p → ℝ) :
    project f (shiftError P b r x y) = scaled P b f x y - r * increment f := by
  rw [shiftError,map_sub,map_smul,map_smul,project_jump];rfl

def changed (hc : Margin h c) (hr : |r / √b.N| ≤ c) (x : Row m p b.N) (i : Fin b.N) :=
  ((hc (take b.K x i) (x i)).shift hr).law

theorem product (x : Row m p b.N) : (push hc hr x).law = batch (changed hc hr x) :=
  Density.tensor _

theorem recenter (x y : Row m p b.N) (f : Node m p → ℝ) :
    project f (shiftError P b r x y) =
      (∑ i, (changed hc hr x i).offset f (y i))/√b.N := by
  have he (i) : (changed hc hr x i).offset f (y i) =
      (group h b x i).offset f (y i) - r/√b.N * increment f := by
    rw [changed,offset,Pair.expectation,sub_add_eq_sub_sub];rfl
  rw [drift,scaled_eq h]
  simp only [he,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,sub_div]
  congr 1
  have := b.sqrt_pos
  field_simp
  rw [sq_sqrt b.N_real.le]

theorem variance (x : Row m p b.N) {f : Node m p → ℝ} (hf : ∀ j, |f j| ≤ B) :
    (push hc hr x).law.E (fun y => (project f (shiftError P b r x y))^2) ≤ B^2 := by
  rw [product]
  simp only [recenter hc hr,div_pow,sq_sqrt b.N_real.le,Chance.div]
  simp only [sq]
  rw [diagonal (changed hc hr x) (fun _ => f) (fun _ => f),div_le_iff₀ b.N_real]
  have hu (ν : Chance (Node m p)) : ν.cov f f ≤ B * B := by
    refine (sub_le_self _ (mul_self_nonneg _)).trans (ν.upper fun j => ?_)
    simpa only [sq] using sq_le_sq.mpr ((hf j).trans (le_abs_self B))
  simpa [mul_comm] using (univ.sum_le_card_nsmul
    (fun i => (changed hc hr x i).cov f f) (B*B) (fun _ _ => hu _))

def coordinate (j : State (size m p)) (u : Node m p) : ℝ := if num u = j then 1 else 0
theorem by_coord (j : State (size m p)) (x : V (size m p)) :
    project (coordinate j) x = x j := by simp [project,coordinate,mul_ite]

theorem spread (x : Row m p b.N) :
    (push hc hr x).law.E (fun y => ‖shiftError P b r x y‖^2) ≤ size m p := by
  simp only [EuclideanSpace.real_norm_sq_eq,Chance.sum]
  have he (j : State (size m p)) :
      (push hc hr x).law.E (fun y => (shiftError P b r x y j)^2) ≤ 1 := by
    have hb (u) : |coordinate j u| ≤ 1 := by unfold coordinate;split <;> norm_num
    simpa only [by_coord,one_pow] using variance hc hr x hb
  exact (sum_le_sum fun j _ => he j).trans_eq (by simp)

end Innovation
end Competing
