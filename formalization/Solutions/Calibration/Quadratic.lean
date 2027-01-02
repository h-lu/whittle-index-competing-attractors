module
public import Solutions.Calibration.Variance

/-! Exact quadratic forms for a mixture of finite innovation laws. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Function
open scoped Classical
namespace Competing.Memory.Calibration
open Node Mass Birth
variable {m p : ℕ} {i : Ctrl m} {k l : Age p} {A : Hardware m p} {P : Plan m p}


def side (i : Fin 2) := decide (i = 1)

theorem side_inj : Injective side := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [side]

def blend (w : Fin 2 → ℝ) : (Bool → ℝ) →ₗ[ℝ] ℝ where
  toFun f := ∑ i, w i * f (side i)
  map_add' x y := by simp [mul_add,sum_add_distrib]
  map_smul' a x := by simp [mul_add,mul_left_comm]

def quad (w : Fin 2 → ℝ) : (Bool → Bool → ℝ) →ₗ[ℝ] ℝ where
  toFun f := ∑ i, ∑ j, w i * f (side i) (side j) * w j
  map_add' x y := by simp [mul_add,add_mul,sum_add_distrib]
  map_smul' a x := by simp [mul_add,mul_assoc,mul_left_comm]

theorem quad_sq (w : Fin 2 → ℝ) (f : Bool → ℝ) :
    quad w (fun a b => f a*f b) = (blend w f)^2 := by
  dsimp only [quad,blend,LinearMap.coe_mk,AddHom.coe_mk]
  rw [sq,sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  ring

theorem posDef_of_quad (f : Bool → Bool → ℝ) (h : ∀ a b, f a b = f b a)
    (hp : ∀ w, w ≠ 0 → 0 < quad w f) :
    (Matrix.of fun i j => f (side i) (side j)).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ (fun w hw => ?_)
  · ext i j
    simp [Matrix.conjTranspose_apply,h (side j) (side i)]
  simpa only [dotProduct,Matrix.mulVec,Matrix.of_apply,Pi.star_apply,star_trivial,
    mul_sum,← mul_assoc,quad,LinearMap.coe_mk,AddHom.coe_mk] using hp w hw

variable {X : Type} [Fintype X]

def center (u : Mass X) (f : Bool → X → ℚ) (x : X) (a : Bool) :=
  (f a x:ℝ) - (u (f a):ℝ)

theorem centered (u : Mass X) (hu : prob u) (f : Bool → X → ℚ) (a b : Bool) :
    ((u (fun y => f a y*f b y) - u (f a)*u (f b):ℚ):ℝ) =
      ∑ x, (coeff u x:ℝ) * (center u f x a * center u f x b) := by
  have hs (x) : (coeff u x:ℝ) * (center u f x a * center u f x b) =
      ↑(coeff u x * (f a x*f b x)) - ↑(coeff u x * f a x)*(u (f b):ℝ) -
      ↑(coeff u x * f b x)*(u (f a):ℝ) + (coeff u x:ℝ)*(u (f a):ℝ)*(u (f b):ℝ) := by
    unfold center;push_cast;ring
  simp only [hs,sum_add_distrib,sum_sub_distrib,← sum_mul,← Rat.cast_sum,basis,total,hu.2]
  push_cast;ring

theorem quad_center (u : Mass X) (hu : prob u) (f : Bool → X → ℚ) (w : Fin 2 → ℝ) :
    quad w (fun a b => ((u (fun y => f a y*f b y) - u (f a)*u (f b):ℚ):ℝ)) =
      ∑ x, (coeff u x:ℝ) * (blend w (center u f x))^2 := by
  have he : (fun a b => ((u (fun y => f a y*f b y) - u (f a)*u (f b):ℚ):ℝ)) =
      ∑ x, (coeff u x:ℝ) • (fun a b => center u f x a * center u f x b) := by
    funext a b
    simp only [centered u hu f,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  rw [he,map_sum]
  simp only [map_smul,quad_sq,smul_eq_mul]

theorem center_contrast (u : Mass X) (f : Bool → X → ℚ) {w : Fin 2 → ℝ}
    {x y : X} (h : blend w (fun a => ((f a x-f a y:ℚ):ℝ)) ≠ 0) :
    ∃ v, blend w (center u f v) ≠ 0 := by
  by_contra! ht
  apply h
  have he : (fun a => ((f a x-f a y:ℚ):ℝ)) = center u f x - center u f y := by
    ext a;simp [center]
  rw [he,map_sub,ht,ht,sub_zero]

end Competing.Memory.Calibration
