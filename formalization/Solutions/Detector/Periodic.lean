module
public import Solutions.Detector.Install
public import Solutions.Calibration.Orbit

/-! Periodicity of the actual linear tests and elimination
of controllers whose two actions are identical. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Function
open scoped Classical
namespace Competing.Calendar
open Memory Memory.Calibration
variable {n : ℕ} {r : ℕ}
variable {B : Board n} {A : Hardware (2*n) (memory n)} {t u : ℕ}
  {G : Screen (2*n)}

theorem seen_cyclic (w : Bool → Fin n → ℚ) (B : Board n) (A : Hardware (2*n) (memory n)) :
    (seen w B).Repeats A (period n) := by
  intro a t u h
  have ht : t%period n = u%period n := h
  have hv (j : ℕ) := sample_mod (w a) _ _ (h.add_right j)
  funext x
  cases x with
  | ctrl i =>
    simp only [Screen.row,seen,ht,hv]
    rw [sample_mod _ _ _ h]
  | slot v z k => simp only [Screen.row,Screen.weight,seen,hv]
  | pool | spare => simp only [Screen.row,seen,sample_mod (w a) _ _ h]

theorem grad_period (hG : G.Repeats A (period n)) (he : t ≡ u [MOD period n]) (i a b) :
    G.gradient A i a b t = G.gradient A i a b u := by
  have h (k) (x d) : G.cov A a b (t+k) x d = G.cov A a b (u+k) x d := by
    simp only [Screen.cov,hG a (he.add_right k),hG b (he.add_right k)]
  simp only [Screen.gradient,Screen.post,Screen.direct,h]

theorem grad_inactive (G : Screen (2*n)) (h : A.Legal) {i} (hi : A.responsive i = false)
    (a b t) : G.gradient A i a b t = 0 := by
  have he : A.step true (.ctrl i) = A.step false (.ctrl i) := by
    rw [Hardware.step,Hardware.step,Hardware.go,Hardware.go,h.same hi]
  have ht (k) : A.effect i k = 0 := by
    rw [Hardware.effect,h.same hi,sub_self,smul_zero]
  simp only [Screen.gradient,Screen.direct,Screen.post,Screen.cov,he,ht,
    LinearMap.zero_apply,neg_zero,sum_const_zero,sub_self,add_zero]

theorem grad_zero (G : Screen (2*n)) {ε θ} (h : B.Built ε θ)
    {i} (hi : ∀ k, B.line i k = 0) (a b t) :
    G.gradient (B.apparatus ε θ) i a b t = 0 :=
  grad_inactive G h.legal ((B.table.make ε θ).idle.mpr hi) a b t

end Competing.Calendar
