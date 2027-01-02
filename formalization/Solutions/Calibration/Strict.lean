module
public import Solutions.Calibration.Quadratic

/-! Every nonconstant projection has strictly positive variance
at every simplex vector, including vectors on the boundary. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Function
open scoped Classical
namespace Competing.Memory.Calibration
open Node Mass Birth
variable {m p : ℕ} {i : Ctrl m} {k l : Age p} {A : Hardware m p} {P : Plan m p}


theorem quad_sum {X : Type} (s : Finset X) (w : Fin 2 → ℝ) (f : X → Bool → Bool → ℝ) :
    quad w (fun a b => ∑ j ∈ s, f j a b) = ∑ j ∈ s, quad w (f j) := by
  rw [← map_sum]
  congr 1;funext a b;simp only [Finset.sum_apply]

theorem quad_mul (w : Fin 2 → ℝ) (c : ℝ) (f : Bool → Bool → ℝ) :
    quad w (fun a b => c * f a b) = c * quad w f :=
  map_smul (quad w) c f

namespace Screen
variable (F : Screen m) {x : V (size m p)} {w : Fin 2 → ℝ} {t : ℕ}

theorem quad_value (h : A.Legal) (w : Fin 2 → ℝ) (t j d) :
    quad w (fun a b => F.value A a b t j d) =
      ∑ x, (coeff (A.step d (num.symm j)) x:ℝ) *
        (blend w (center (A.step d (num.symm j)) (fun a => F.row A.ρ a t) x))^2 :=
  quad_center _ (h.step_prob ..) _ _

theorem quad_noise (A : Hardware m p) (w : Fin 2 → ℝ) (q t x) :
    quad w (fun a b => F.noise A a b t x q) =
      ∑ j, ∑ d, z q x j d * quad w (fun a b => F.value A a b t j d) := by
  unfold noise
  rw [quad_sum _ w (fun j a b => ∑ d, z q x j d * F.value A a b t j d)]
  refine sum_congr rfl fun j _ => ?_
  rw [quad_sum _ w (fun d a b => z q x j d * F.value A a b t j d)]
  exact sum_congr rfl fun d _ => quad_mul w _ (fun a b => F.value A a b t j d)

theorem quad_nonneg (h : A.Legal) (hx : simplex x) (w : Fin 2 → ℝ) (q t) :
    0 ≤ quad w (fun a b => F.noise A a b t x q) := by
  rw [quad_noise]
  refine sum_nonneg fun j _ => sum_nonneg fun d _ =>
    mul_nonneg (Support.priority_pos hx ..) ?_
  rw [quad_value F h]
  exact sum_nonneg fun y _ => mul_nonneg (Rat.cast_nonneg.mpr (h.step_pos ..).le) (sq_nonneg _)

theorem quad_pos (h : A.Legal) (hx : simplex x)
    (hb : blend w (fun a => (F.bit a t:ℝ)) ≠ 0) (q) :
    0 < quad w (fun a b => F.noise A a b t x q) := by
  have hp (j d) : 0 < quad w (fun a b => F.value A a b t j d) := by
    rw [quad_value F h]
    have he : blend w (fun a => ((F.row (p := p) A.ρ a t (.pool true) -
        F.row (p := p) A.ρ a t (.pool false):ℚ):ℝ)) ≠ 0 := by
      convert hb using 2
      funext a
      simp [row];ring
    obtain ⟨v,hv⟩ := center_contrast (A.step d (num.symm j)) (fun a => F.row A.ρ a t) he
    refine sum_pos' (fun y _ => mul_nonneg (Rat.cast_nonneg.mpr (h.step_pos ..).le)
      (sq_nonneg _)) ⟨v,mem_univ _,?_⟩
    exact mul_pos (Rat.cast_pos.mpr (h.step_pos ..)) (sq_pos_of_ne_zero hv)
  have hs := Support.priority_total hx q
  obtain ⟨j,hj,hj'⟩ := exists_ne_zero_of_sum_ne_zero (hs.trans_ne one_ne_zero)
  obtain ⟨d,hd,hd'⟩ := exists_ne_zero_of_sum_ne_zero hj'
  rw [quad_noise]
  have hn (u) (e) := mul_nonneg (Support.priority_pos hx q u e) (hp u e).le
  exact sum_pos' (fun u _ => sum_nonneg fun e _ => hn u e)
    ⟨j,hj,sum_pos' (fun e _ => hn j e)
      ⟨d,hd,mul_pos (lt_of_le_of_ne' (Support.priority_pos hx ..) hd') (hp j d)⟩⟩

end Screen
end Competing.Memory.Calibration
