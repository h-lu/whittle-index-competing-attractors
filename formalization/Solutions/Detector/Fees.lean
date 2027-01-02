module
public import Solutions.Detector.Usage

/-! Recover the rational covariance from the finite reference
weights and the time-indexed rational table of payments. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Function
open scoped Classical
namespace Competing.Calendar
open Memory Memory.Calibration
variable {n : ℕ} {r : ℕ}
variable {P : Layout n} {w δ ε : ℚ} {θ : Trim n} {β : ℝ} {x : Fin n → ℝ}
  {v : Fin n → ℚ} {G : Screen (2*n)} {A : Hardware (2*n) (memory n)}

def levy (i : Pos n) (x : ℚ) := if ref i then x else -x

theorem levy_real (i : Pos n) (x) : (levy i x:ℝ) = Screen.adjust i x := by
  unfold levy Screen.adjust;split <;> simp

def entry (G : Screen (2*n)) (B : Board n) (ε : ℚ) (θ : Trim n) (v : Fin n → ℚ) (a b : Bool) :=
  let D := B.apparatus ε θ
  ∑ t ∈ range (period n), (D.station (fun y => G.cov D a b (t+1) y (normal y)) +
    ∑ i, payment B ε v t i * levy i (G.gradient D i a b t))

theorem payment_eq (h : Pattern P w δ β x) (hb : (P.board w δ).Built ε θ)
    (hg : G.Repeats ((P.board w δ).apparatus ε θ) (period n))
    (hv : Compatible G ((P.board w δ).apparatus ε θ) x v) (a b t i) :
    let B := P.board w δ
    let D := B.apparatus ε θ
    D.feed (B.wave β x) t i * Screen.adjust i (G.gradient D i a b t) =
      (payment B ε v t i:ℝ)*Screen.adjust i (G.gradient D i a b t) := by
  dsimp only
  have hz (i : Pos n) (hi : ∀ k, (P.board w δ).line i k = 0) :
      Screen.adjust i (G.gradient ((P.board w δ).apparatus ε θ) i a b t) = 0 := by
    simp [Screen.adjust,grad_zero G hb hi]
  cases hi : ref i with
  | false => rw [usage_C h _ hi]
  | true =>
    rcases block (of_decide_eq_true hi) with rfl|⟨j,rfl⟩|⟨j,rfl⟩
    · rw [hz _ (Board.end_line _),mul_zero,mul_zero]
    · rw [hz _ (Board.flat_line _ j),mul_zero,mul_zero]
    by_cases hm : mask x t j = (marked v t j:ℝ)
    · rw [usage_gate h,payment,hi,ite_eq_left rfl,choose_gate,hm]
      simp [Layout.board]
    obtain ⟨ht,he⟩ := marked_at hm
    rw [grad_period hg ht,hv j he]
    simp [Screen.adjust]

theorem tally_eq (h : Pattern P w δ β x) (hb : (P.board w δ).Built ε θ)
    (hg : G.Repeats ((P.board w δ).apparatus ε θ) (period n))
    (hv : Compatible G ((P.board w δ).apparatus ε θ) x v) (a b) :
    let B := P.board w δ
    G.tally (B.apparatus ε θ) (B.wave β x) a b = (entry G B ε θ v a b:ℝ) := by
  simp only [Screen.tally,entry,Rat.cast_sum,Rat.cast_add,Rat.cast_mul,levy_real,
    G.nominal_station,payment_eq h hb hg hv]

theorem orbit_entry {q} (h : Cycle P w δ ε θ q x)
    (hg : G.Repeats ((P.board w δ).apparatus ε θ) (period n))
    (hv : Compatible G ((P.board w δ).apparatus ε θ) x v) (a b) :
    let B := P.board w δ
    (∑ t ∈ range (period n), G.noise (B.apparatus ε θ) a b (t+1)
      (orbit P w δ ε θ q x t) q) = (entry G B ε θ v a b:ℝ) :=
  (Screen.total hg h.built.legal (Board.wave_cyclic ..) h.measured a b).trans
    (tally_eq h.scalar h.built hg hv a b)

end Competing.Calendar
