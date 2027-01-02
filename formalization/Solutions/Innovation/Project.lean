module
public import Solutions.Innovation.Law
public import Solutions.Chance.Covariance

/-! Projecting a population innovation gives a normalized sum of independent centered label readings. -/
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

open Real

def project (f : Node m p → ℝ) : V (size m p) →ₗ[ℝ] ℝ where
  toFun x := ∑ j, x j * f (num.symm j)
  map_add' x y := by simp [add_mul,sum_add_distrib]
  map_smul' c x := by simp [mul_sum,mul_assoc]

def scaled (P : Plan m p) (b : Budget) (f : Node m p → ℝ) (x y : Row m p b.N) :=
  √b.N * project f (diff P b x y)

variable (h : P.Admissible) (b : Budget)
def group (x : Row m p b.N) (i : Fin b.N) := kernel h (take b.K x i) (x i)

theorem project_point (x : Row m p b.N) (f : Node m p → ℝ) :
    project f (point b x) = (∑ i, f (x i)) / b.N := by
  simp only [project,LinearMap.coe_mk,AddHom.coe_mk,at_state,div_mul_eq_mul_div,
    ← sum_div,← sum_boole,sum_mul,ite_mul,one_mul,zero_mul]
  rw [sum_comm];simp

theorem project_center (x : Row m p b.N) (f : Node m p → ℝ) :
    project f (centre P b x) = (∑ i, (group h b x i).E f) / b.N := by
  have hd := h.legal.stochastic 0
  have he (j) : centre P b x j = (∑ i, (group h b x i).pm (num.symm j))/b.N := by
    have hl : centre P b x = Concentration.center (P.device.arm 0).real (num ∘ x) (move b x) :=
      (step_center hd _ _ (quotas b x)).symm
    rw [hl,Concentration.center_coord hd]
    simp [group,row h 0,act_move]
  simp only [project,LinearMap.coe_mk,AddHom.coe_mk,he,div_mul_eq_mul_div,← sum_div,sum_mul]
  rw [sum_comm]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [Chance.expand]
  exact Fintype.sum_equiv num.symm _ _ fun _ => rfl

theorem scaled_eq (x y : Row m p b.N) (f : Node m p → ℝ) :
    scaled P b f x y =
      (∑ i, (group h b x i).offset f (y i)) / √b.N := by
  rw [scaled,diff,map_sub,project_point,project_center h]
  simp only [Chance.offset,sum_sub_distrib,← sub_div]
  have := b.sqrt_pos;have := b.N_real
  field_simp
  rw [sq_sqrt this.le,mul_comm]

theorem centered (x : Row m p b.N) (f : Node m p → ℝ) :
    (next h x (take b.K x)).E (scaled P b f x) = 0 := by
  have he : scaled P b f x = fun y => (∑ i, (group h b x i).offset f (y i)) / √b.N :=
    funext fun y => scaled_eq h ..
  rw [he]
  change (Chance.batch (group h b x)).E _ = _
  simp only [Chance.div,Chance.sum,Chance.marginal,Chance.offset_zero,sum_const_zero,zero_div]

theorem covariance (x : Row m p b.N) (f g : Node m p → ℝ) :
    (next h x (take b.K x)).E (fun y => scaled P b f x y * scaled P b g x y) =
      (∑ i, (group h b x i).cov f g) / b.N := by
  change (Chance.batch (group h b x)).E _ = _
  simp only [scaled_eq h,div_mul_div_comm,mul_self_sqrt b.N_real.le,Chance.div]
  rw [Chance.diagonal (group h b x) (fun _ => f) (fun _ => g)]

end Innovation
end Competing
