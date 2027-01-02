module
public import Solutions.Detector.Intermediate
public import Solutions.Calibration.Strict

/-! At its own innovation date each positive receiver separates
the two reservoirs in exactly one direction. This proves strict
definiteness for a period of actual conditional covariance matrices. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Function
open scoped Classical
namespace Competing.Calendar
open Memory Memory.Calibration
variable {n : ℕ} {r : ℕ}


variable {P : Layout n} {w δ ε : ℚ} {θ : Trim n} {q : ℝ} {x : Fin n → ℝ}
  {G : Screen (2*n)}

def rawMatrix (G : Screen (2*n)) (P : Layout n) (w δ ε : ℚ) (θ : Trim n)
    (q : ℝ) (x : Fin n → ℝ) (a b : Bool) :=
  ∑ t ∈ range (period n), G.noise ((P.board w δ).apparatus ε θ) a b (t+1)
      (orbit P w δ ε θ q x t) q

theorem raw_symm (G : Screen (2*n)) (P : Layout n) (w δ ε θ q x a b) :
    rawMatrix G P w δ ε θ q x a b = rawMatrix G P w δ ε θ q x b a := by
  simp only [rawMatrix,Screen.noise,Screen.value,G.cov_symm _ a b]

theorem raw_pos (h : Cycle P w δ ε θ q x) {u}
    (hu : ∃ i : Fin n, blend u (fun a => (G.bit a (stamp i):ℝ)) ≠ 0) :
    0 < quad u (rawMatrix G P w δ ε θ q x) := by
  let A := (P.board w δ).apparatus ε θ
  let f := fun (t : ℕ) a b => G.noise A a b (t+1) (orbit P w δ ε θ q x t) q
  have he : quad u (rawMatrix G P w δ ε θ q x) =
      ∑ t ∈ range (period n), quad u (f t) := quad_sum _ _ f
  obtain ⟨i,hi⟩ := hu
  rw [he]
  refine sum_pos' (fun t _ => G.quad_nonneg h.built.legal (h.simplex t) u q (t+1))
    ⟨stamp i - 1,mem_range.mpr (by have := phase_lt i;omega),?_⟩
  refine G.quad_pos h.built.legal (h.simplex _) ?_ q
  rwa [Nat.sub_add_cancel (show 1 ≤ stamp i from slot_pos i)]

namespace Logic.Table
variable {Y : Type} [Fintype Y] (U : Table Y)

theorem separate (w δ) (u : Fin 2 → ℝ) (hu : u ≠ 0) :
    ∃ j : Fin U.circuit.n, blend u (fun a => ((U.projection w δ).bit a (stamp j):ℝ)) ≠ 0 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hu
  let j := U.receiver (side i) true
  have hj := U.group_receiver (side i) true
  refine ⟨j,?_⟩
  change (∑ k, u k * (sampleAt (U.coeff (side k)) (stamp j):ℝ)) ≠ 0
  simp only [sample_phase]
  rw [sum_eq_single i]
  · exact mul_ne_zero hi (Rat.cast_ne_zero.mpr (U.positive_copy hj).ne')
  · intro k _ hk;rw [U.other_copy hj (side_inj.ne hk),Rat.cast_zero,mul_zero]
  simp

def unscaled (w δ ε) (θ : Trim U.circuit.n) (v : Y → ℚ) :=
  entry (U.projection w δ) (U.circuit.layout.board w δ) ε θ (U.baseRow v)

def covariance (w δ ε : ℚ) (θ : Trim U.circuit.n) (v : Y → ℚ) : QCov :=
  fun i j => U.unscaled w δ ε θ v (side i) (side j) / (3*(ε*w)^2)

variable {U} {θ : Trim U.circuit.n} {v : Y → ℚ}

theorem common (h : Quiet U.P v) (hp : U.circuit.layout.Room w δ)
    (hb : (U.circuit.layout.board w δ).Built ε θ) (hc : U.Calibrated w δ ε θ)
    (hq : ((U.circuit.layout.board w δ).apparatus ε θ).β q ∈ Set.Icc 0 ((δ:ℝ)/20)) :
    let y := U.periodRow v (((U.circuit.layout.board w δ).apparatus ε θ).β q / w)
    Cycle U.circuit.layout w δ ε θ q y ∧
      ∀ a b, rawMatrix (U.projection w δ) U.circuit.layout w δ ε θ q y a b =
        (U.unscaled w δ ε θ v a b:ℝ) := by
  have hh : Cycle U.circuit.layout w δ ε θ q _ := ⟨hb,interim_pattern h hp hq⟩
  exact ⟨hh,fun a b => orbit_entry hh (seen_cyclic U.coeff (U.circuit.layout.board w δ) _) (interim_compatible hc v _) a b⟩

theorem definite (h : Quiet U.P v) (hp : U.circuit.layout.Room w δ)
    (hb : (U.circuit.layout.board w δ).Built ε θ) (hc : U.Calibrated w δ ε θ) :
    (Matrix.of fun i j => (U.covariance w δ ε θ v i j:ℝ)).PosDef := by
  obtain ⟨hh,he⟩ := common (q := 1/2) h hp hb hc
    (by rw [Hardware.β,sub_self,zero_div];exact ⟨le_rfl,by linarith [hp.lower]⟩)
  let c := (3*(ε*w)^2:ℚ)
  have hd : 0 < (c:ℝ) := Rat.cast_pos.mpr (by
    have h₁ := hb.slow.pos;have h₂ := hp.pos;unfold c;positivity)
  let f := fun a b => ((U.unscaled w δ ε θ v a b/c:ℚ):ℝ)
  refine posDef_of_quad f ?_ ?_
  · intro a b;dsimp only [f];rw [Rat.cast_div,Rat.cast_div,← he,← he,raw_symm]
  intro u hu
  have hn := raw_pos hh (U.separate w δ u hu)
  have hf : f = fun a b => (c:ℝ)⁻¹ * rawMatrix (U.projection w δ) U.circuit.layout
      w δ ε θ (1/2) (U.periodRow v (((U.circuit.layout.board w δ).apparatus ε θ).β (1/2)/w)) a b := by
    funext a b;dsimp only [f];rw [he,Rat.cast_div,div_eq_inv_mul]
  rw [hf,quad_mul]
  exact mul_pos (inv_pos.mpr hd) hn

end Logic.Table
end Competing.Calendar
