module
public import Solutions.Calibration.Direct

/-! A scalar entry of the projected innovation covariance, using
the actual active and passive masses in the finite-state model. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Function
open scoped Classical
namespace Competing.Memory.Calibration
open Node Mass Birth
variable {m p : ℕ} {i : Ctrl m} {k l : Age p} {A : Hardware m p} {P : Plan m p}
namespace Screen
variable (F : Screen m) {r j : ℕ} {a b : Bool} {q : ℚ}
open Support
variable {x : V (size m p)} {u : ℝ} {t : ℕ}

def test (A : Hardware m p) (a : Bool) (t : ℕ) (x : State (size m p)) :=
  (F.row A.ρ a t (num.symm x):ℝ)

def value (A : Hardware m p) (a b : Bool) (t : ℕ) (x : State (size m p)) (d : Bool) :=
  (F.cov A a b t (num.symm x) d:ℝ)

def noise (A : Hardware m p) (a b : Bool) (t : ℕ) (x : V (size m p)) (q : ℝ) :=
  ∑ j, ∑ d, z q x j d * F.value A a b t j d

def nominal (A : Hardware m p) (a b : Bool) (t : ℕ) : V (size m p) →ₗ[ℝ] ℝ where
  toFun x := ∑ j, x j * F.value A a b t j (normal (num.symm j))
  map_add' x y := by simp [add_mul,sum_add_distrib]
  map_smul' a x := by simp [mul_sum,mul_assoc]

def adjust (i : Ctrl m) (v : ℚ) : ℝ := if ref i then (v:ℝ) else -(v:ℝ)

theorem adjust_add (i : Ctrl m) (x y) : adjust i (x+y) = adjust i x + adjust i y := by
  unfold adjust;split <;> push_cast <;> ring

theorem noise_eq (A : Hardware m p) (a b t x q) :
    F.noise A a b (t+1) x q = F.nominal A a b (t+1) x +
      ∑ i, usage q x i * adjust i (F.direct A i a b t) := by
  rw [noise,← sub_eq_iff_eq_add']
  simp only [nominal,LinearMap.coe_mk,AddHom.coe_mk,← sum_sub_distrib]
  symm
  refine Fintype.sum_of_injective _ (place_inj m p) _ _ ?_ ?_
  · intro i hi
    obtain ⟨v,rfl⟩ := num.surjective i
    simp only [Fintype.sum_bool,priority_true,priority_false,value,Equiv.symm_apply_apply]
    cases v with
    | ctrl i => exact (hi ⟨i,rfl⟩).elim
    | _ =>
      simp only [cov,Hardware.step,Hardware.go,LinearMap.add_apply,
        LinearMap.smul_apply,smul_eq_mul]
      ring
  intro i
  simp only [usage,opposite,adjust,direct,place,Equiv.symm_apply_apply,normal,
    Fintype.sum_bool,priority_true,priority_false,value,Rat.cast_sub]
  cases ref i <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> ring

theorem nominal_array (A : Hardware m p) (a b t) (v : Mass (Node m p)) :
    F.nominal A a b t (array v) = (v (fun y => F.cov A a b t y (normal y)):ℝ) := by
  simp only [nominal,LinearMap.coe_mk,AddHom.coe_mk,array,vec_apply,value,← Rat.cast_mul,
    ← Rat.cast_sum]
  exact congrArg (Rat.cast (K := ℝ)) (Mass.change v num (fun j =>
    F.cov A a b t (num.symm j) (normal (num.symm j))) |>.trans (by simp [comp_def]))

theorem nominal_station (A : Hardware m p) (a b t) :
    F.nominal A a b t A.π =
      (A.station (fun y => F.cov A a b t y (normal y)):ℝ) :=
  F.nominal_array A a b t A.station

end Screen
end Competing.Memory.Calibration
