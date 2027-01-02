module
public import Solutions.Find.Build
public import Solutions.Detector.Definite

/-! Compute the stationary row, reward correction and rational
arm in the order of the reviewed encoding. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset
open scoped Classical
namespace Competing
open Alg
variable {X U : Type} [Primcodable U] {u : X → U}
namespace Memory
open Birth Mass
variable {J I : Type} {p m : ℕ} {a : X → ℚ} {ε : X → ℚ} {S : Table m p}
  {θ : X → Ctrl m → Tilt p}
open Node Calibration
namespace Readable
variable {A : X → Hardware m p} (h : Readable u A)
include h

theorem survival : PR u (fun x => (A x).ρ) := Reads.survive h.scale

theorem iterate (t : ℕ) {f : X → Node m p → ℚ} (hf : ∀ j, PR u (fun x => f x j))
    (j : Node m p) : PR u (fun x => (A x).iterate t (f x) j) := by
  induction t generalizing j with
  | zero => exact hf j
  | succ t ih =>
    simp only [Hardware.iterate,Function.iterate_succ_apply',Hardware.evolve]
    exact (h.step (normal j) j).eval ih

theorem station {f : X → Node m p → ℚ} (hf : ∀ j, PR u (fun x => f x j)) :
    PR u (fun x => (A x).station (f x)) := by
  simp only [Hardware.station_apply]
  exact h.iterate _ hf _

theorem pi : PR u (fun x => vecCode (A x).πQ) :=
  PR.fixedVec fun i => h.station (f := fun _ => flag (num.symm i)) fun _ => PR.const _

theorem response (y : Node m p) : PM u (fun x => (A x).response y) := by
  cases y
  case ctrl i =>
    intro j
    simp only [coeff,Hardware.response_apply]
    exact PR.fsum _ fun k => h.effect i k j
  all_goals exact PM.const 0

theorem arm {v : X → QVec (size m p)} (hv : ∀ i, PR u (fun x => v x i)) :
    PR u (fun x => ((A x).arm (v x)).code) := by
  apply PR.fixedArm
  · exact fun a i j => h.step a (num.symm i) (num.symm j)
  intro a i
  cases a
  · exact PR.const 0
  exact (hv i).minus (PR.fsum _ fun j => (h.response (num.symm i) (num.symm j)).mul
    (((hv j).minus (hv i)).qmax (PR.const 0)))

theorem simulation {z : X → ℕ → ℝ} (hz : ∀ i, QR u (fun x => z x i)) (t) :
    VR u (fun x => (A x).sim (z x) t) := by
  induction t with
  | zero => exact (PR.const _).vr h.pi
  | succ t ih =>
    simp only [Hardware.sim_step,scan_eq]
    have hg := ih.through (i := fun _ => D₀ m p) (PR.const _)
    exact ih.fluid (hg.minus (h.scale.qr.mul (hz t))) (h.arm (v := fun _ => 0) (fun _ => PR.const _))

end Readable
end Memory

namespace Calendar.Circuit
variable {I : Type} [Fintype I] (C : Circuit I) (on : I → Bool) (w δ : ℚ) {ε : X → ℚ}

theorem values_pr (he : PR u ε) (i) : PR u (fun x => C.values on w δ (ε x) i) := by
  let B := C.layout.board w δ
  have h : PR u (fun x => C.multiplier on w δ (ε x)) :=
    (PR.const _).div (he.mul (PR.const _))
  exact h.mul (PR.const ((B.weights (C.pool C.tape) 0).raw _ _ i))

end Calendar.Circuit
end Competing
