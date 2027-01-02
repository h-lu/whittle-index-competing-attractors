module
public import Solutions.Passage.Route

/-! Endpoint perturbations are paid only once at each end, even on
very long paths. Quota perturbations are charged once per step. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Real
namespace Competing.Arm
variable {d : ℕ} {D : Arm d} {q q' ε δ : ℝ}
  {x y x' y' : V d} {n : ℕ} {a : ℝ}

theorem step_change_le (hD : D.Stochastic) (hP : D.positive) (hx : simplex x)
    (hy : simplex y) (hx' : simplex x') (hy' : simplex y')
    (he : |q-q'| + tv x x' + tv y y' ≤ δ) (hb : D.stepMod * √δ ≤ ε) :
    D.oneCost q' x' y' ≤ D.oneCost q x y + ε := by
  have h := (oneCost_mod hD hP q q' hx hy hx' hy').trans
    ((mul_le_mul_of_nonneg_left (sqrt_le_sqrt he) (stepMod_nonneg hP)).trans hb)
  linarith [(abs_le.mp h).1]

namespace Route

theorem destination (h : D.Route q x y n a) (hD : D.Stochastic) (hP : D.positive)
    (hy' : simplex y') (he : tv y y' ≤ δ) (hb : D.stepMod * √δ ≤ ε) :
    D.Route q x y' n (a+ε) := by
  induction h with
  | one hx hy ha =>
    exact .one hx hy' ((step_change_le (q := q) (q' := q) hD hP hx hy hx hy'
      (by simpa using he) hb).trans (by linarith))
  | cons hx ht ha ih => exact .cons hx (ih he) (by linarith)

theorem source (h : D.Route q x y n a) (hD : D.Stochastic) (hP : D.positive)
    (hx' : simplex x') (he : tv x x' ≤ δ) (hb : D.stepMod * √δ ≤ ε) :
    D.Route q x' y n (a+ε) := by
  cases h with
  | one hx hy ha =>
    have hh := step_change_le (q := q) (q' := q) hD hP hx hy hx' hy (by simpa using he) hb
    exact .one hx' hy (by linarith)
  | cons hx ht ha =>
    have hh := step_change_le (q := q) (q' := q) hD hP hx ht.start hx' ht.start (by simpa using he) hb
    exact .cons hx' ht (by linarith)

theorem quota (h : D.Route q x y n a) (hD : D.Stochastic) (hP : D.positive)
    (he : |q-q'| ≤ δ) (hb : D.stepMod * √δ ≤ ε) :
    D.Route q' x y n (a+n*ε) := by
  induction h with
  | one hx hy ha =>
    have hh := step_change_le (q := q) (q' := q') hD hP hx hy hx hy (by simpa using he) hb
    exact .one hx hy (by push_cast; linarith)
  | cons hx ht ha ih =>
    have hh := step_change_le (q := q) (q' := q') hD hP hx ht.start hx ht.start (by simpa using he) hb
    exact .cons hx ih (by push_cast; linarith)

end Route

theorem passage_change_le (hD : D.Stochastic) (hP : D.positive) (q : ℝ)
    (hx : simplex x) (hy : simplex y) (hx' : simplex x') (hy' : simplex y')
    (he : tv x x' ≤ δ) (he' : tv y y' ≤ δ) (hb : D.stepMod * √δ ≤ ε) :
    D.passage q x' y' - D.passage q x y ≤ 2*ε := by
  apply le_of_forall_pos_le_add
  intro r hr
  obtain ⟨n,hn⟩ := Route.approx D q hx hy hr
  have ht := ((hn.source hD hP hx' he hb).destination hD hP hy' he' hb).cost hD hP
  linarith

theorem passage_change (hD : D.Stochastic) (hP : D.positive) (q : ℝ)
    (hx : simplex x) (hy : simplex y) (hx' : simplex x') (hy' : simplex y')
    (he : tv x x' ≤ δ) (he' : tv y y' ≤ δ) (hb : D.stepMod * √δ ≤ ε) :
    |D.passage q x y - D.passage q x' y'| ≤ 2*ε := by
  exact abs_sub_le_iff.mpr ⟨passage_change_le hD hP q hx' hy' hx hy (by rwa [tv_symm])
    (by rwa [tv_symm]) hb,passage_change_le hD hP q hx hy hx' hy' he he' hb⟩

end Competing.Arm
