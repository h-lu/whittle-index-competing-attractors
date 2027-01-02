module
public import Solutions.Locked.Simulation

/-! Lift from the scalar recursion to simplex vectors on the true
Whittle mean orbit. State reconstruction uses two memories of
simulation so that every subsequent date is past the initial margin. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Competing.Memory
namespace Competing.Calendar
variable {n t u : ℕ} {A : Hardware (2*n) (memory n)} {y : ℕ → ℝ}

def site (A : Hardware (2*n) (memory n)) (y : ℕ → ℝ) (t : ℕ) :=
  A.sim y (t + 2*span n)

theorem settled (n t) : memory n + 2 ≤ t + 2*span n := by rw [span_eq];omega

theorem later₂ (n t) : t+2*span n ≡ t [MOD period n] := by
  rw [two_mul,← add_assoc]
  exact (later ..).trans (later ..)

theorem site_formula (h : A.Legal) (y t) :
    site A y t = A.π + A.history (A.feed y) (t+2*span n) :=
  h.sim_formula _ (settled ..)

theorem site_cyclic (h : A.Legal) (hy : cyclic n y) : cyclic n (site A y) := by
  intro t u he
  rw [site_formula h,site_formula h]
  refine congrArg _ (sum_congr rfl fun k _ => ?_)
  have hh := back_same (by omega) (by omega) (he.add_right (2*span n)) k
  change A.impact k (A.feed y (back _ k)) = A.impact k (A.feed y (back _ k))
  rw [Hardware.feed,Hardware.feed,hy hh]

theorem site_low (h : A.Legal) (y t) : 2*(A.ε:ℝ) ≤ site A y t (low _ _) := by
  rw [site]
  exact h.sim_low y (by have := span_pos n;omega)

theorem site_step (h : A.Legal) (hy : cyclic n y) {q}
    (he : A.y q (site A y t) = y t) (v) :
    (A.arm v).real.fluid q (site A y t) = site A y (t+1) := by
  unfold site at *
  rw [show t+1+2*span n = t+2*span n+1 by omega]
  exact (h.follows_sim y q v (he.trans (hy (later₂ n t)).symm)).symm

variable {i : Fin n} {x : Fin n → ℝ} {P : Layout n} {w δ ε : ℚ} {θ : Trim n} {q : ℝ}

def reading (P : Layout n) (w δ ε : ℚ) (θ : Trim n) (q : ℝ) (x) :=
  let B := P.board w δ
  B.wave ((B.apparatus ε θ).β q) x

def orbit (P : Layout n) (w δ ε : ℚ) (θ : Trim n) (q : ℝ) (x) :=
  site ((P.board w δ).apparatus ε θ) (reading P w δ ε θ q x)

structure Cycle (P : Layout n) (w δ ε : ℚ) (θ : Trim n) (q : ℝ) (x : Fin n → ℝ) : Prop where
  built : (P.board w δ).Built ε θ
  scalar : Pattern P w δ (((P.board w δ).apparatus ε θ).β q) x

namespace Cycle
variable (h : Cycle P w δ ε θ q x)
include h

theorem simplex (t) : Competing.simplex (orbit P w δ ε θ q x t) :=
  (h.built.legal.simulation (reading P w δ ε θ q x) (t+2*span n)).1

theorem preset (t) :
    ((P.board w δ).apparatus ε θ).Preset (orbit P w δ ε θ q x t) :=
  (h.built.legal.simulation (reading P w δ ε θ q x) (t+2*span n)).2

theorem low (t) :
    2*(((P.board w δ).apparatus ε θ).ε:ℝ) ≤ orbit P w δ ε θ q x t (Memory.low (2*n) (memory n)) :=
  by unfold orbit;exact site_low h.built.legal (reading P w δ ε θ q x) t

theorem periodic : cyclic n (orbit P w δ ε θ q x) :=
  site_cyclic h.built.legal (Board.wave_cyclic ..)

theorem measured (t) :
    ((P.board w δ).apparatus ε θ).y q (orbit P w δ ε θ q x t) =
      reading P w δ ε θ q x t := by
  let B := P.board w δ
  let A := B.apparatus ε θ
  let y := reading P w δ ε θ q x
  let s := t+2*span n
  have hr : cyclic n y := Board.wave_cyclic ..
  have he : (fun a => clip 1 (-y a)) = full n := funext h.scalar.active
  have hh := h.built.legal.sim_reading y h.built.balanced q (settled n t)
  rw [he,h.built.delayed (fun k => full_unit ..)] at hh
  have hz : B.residual (A.β q) (full n) y s = 0 :=
    Board.residual_zero _ h.scalar.gates (by unfold s;omega)
  exact hh.trans ((sub_eq_zero.mp hz).symm.trans (hr (later₂ n t)))

theorem step (v : Values n) (t) :
    let O := orbit P w δ ε θ q x
    (((P.board w δ).apparatus ε θ).arm v).real.fluid q (O t) = O (t+1) := by
  have hr : cyclic n (reading P w δ ε θ q x) := Board.wave_cyclic ..
  exact site_step h.built.legal hr (h.measured t) v

theorem iterate (v : Values n) (t u) :
    let O := orbit P w δ ε θ q x
    ((((P.board w δ).apparatus ε θ).arm v).real.fluid q)^[u] (O t) = O (t+u) := by
  induction u with
  | zero => dsimp only;rw [Function.iterate_zero_apply,Nat.add_zero]
  | succ u ih =>
    dsimp only at *
    rw [Function.iterate_succ_apply',ih,h.step,Nat.add_assoc]

end Cycle
end Competing.Calendar
