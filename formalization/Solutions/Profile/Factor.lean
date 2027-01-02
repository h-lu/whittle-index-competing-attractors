module
public import Solutions.Profile.Wedge

/-! The lower triangular factor of the actual covariance. Characteristic
functions identify the pushforward of the product measure exactly. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Matrix
open scoped Classical RealInnerProductSpace
namespace Competing.Gauss
variable {S : Mat 2}

def shift (S : Mat 2) := S 1 0 / S 0 0
def width (S : Mat 2) := √S.det / S 0 0
def lift (S : Mat 2) (z : ℝ × ℝ) : V 2 :=
  vec ![√(S 0 0) * z.1,√(S 0 0) * (shift S * z.1 + width S * z.2)]

theorem width_pos (hs : S.PosDef) : 0 < width S :=
  div_pos (sqrt_pos.mpr hs.det_pos) hs.diag_pos

theorem continuous_lift (S : Mat 2) : Continuous (lift S) := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp (continuous_pi fun i => ?_)
  fin_cases i <;> simp <;> fun_prop

theorem quad (hs : S.PosDef) (t : V 2) :
    t.ofLp ⬝ᵥ S.mulVec t.ofLp =
      (√(S 0 0)*(t 0 + shift S * t 1))^2 + (√(S 0 0)*width S * t 1)^2 := by
  have h0 : 0 < S 0 0 := hs.diag_pos
  have he : S 0 1 = S 1 0 := by simpa using hs.isHermitian.apply 1 0
  simp only [Matrix.mulVec,dotProduct,State,Fin.sum_univ_two,shift,width,mul_pow,div_pow,
    sq_sqrt h0.le,sq_sqrt hs.det_pos.le]
  rw [Matrix.det_fin_two,he]
  field_simp
  ring

theorem char (S : Mat 2) (t : V 2) :
    charFun (pair.map (lift S)) t =
      charFun (gaussianReal 0 1) (√(S 0 0)*(t 0 + shift S * t 1)) *
      charFun (gaussianReal 0 1) (√(S 0 0)*width S * t 1) := by
  rw [charFun_apply,integral_map (continuous_lift S).aemeasurable (by fun_prop),
    charFun_apply,charFun_apply,← integral_prod_mul]
  refine integral_congr_ae (.of_forall ?_)
  rintro ⟨x,y⟩
  dsimp only
  rw [← Complex.exp_add]
  congr 1
  simp only [PiLp.inner_apply,State,Fin.sum_univ_two,Real.inner_apply,lift,vec,
    Matrix.cons_val_zero,Matrix.cons_val_one,Complex.ofReal_mul,Complex.ofReal_add]
  ring

theorem distribution (hs : S.PosDef) :
    pair.map (lift S) = multivariateGaussian 0 S := by
  apply Measure.ext_of_charFun
  ext1 t
  rw [char,charFun_gaussianReal,charFun_gaussianReal,
    charFun_multivariateGaussian hs.posSemidef,quad hs,← Complex.exp_add]
  simp only [inner_zero_right,Complex.ofReal_zero,Complex.ofReal_add,Complex.ofReal_pow,
    NNReal.coe_one,Complex.ofReal_one]
  congr 1
  ring

end Competing.Gauss
