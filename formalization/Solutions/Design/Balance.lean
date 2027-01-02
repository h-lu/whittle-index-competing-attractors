module
public import Solutions.Design.Slacks

/-! Input and tape slopes of the D costs and the compensating price
on the first low state. The actual C multipliers are obtained from
the calendar coefficients, before any quota is selected. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Competing.Memory
namespace Competing.Calendar
variable {n : ℕ}

def nextFlat (i : Fin n) : Pos n := ⟨2*i.val+2,by omega⟩

theorem next_le (i : Fin n) : nextFlat i ≤ d0 (2*n) := by
  rw [Fin.le_def,nextFlat,d0];simp;omega

theorem gate_next (i : Fin n) : gate i < nextFlat i := Nat.lt_succ_self _

def upper (i : Pos n) :=
  if i < d0 (2*n) then abovePrice (2*n) (memory n) (place _ _ i) else 0

theorem upper_bounds {i : Pos n} (hi : i < d0 (2*n)) :
    upper i ∈ Set.Icc (1:ℚ) 2 := by
  rw [upper,ite_eq_left hi]
  exact above_price (show place _ _ i < D₀ (2*n) (memory n) from place_strict _ _ hi)

theorem after_le (i : Fin n) : upper (nextFlat i) ≤ 2 := by
  rcases (next_le i).eq_or_lt with he|hl
  · simp [he,upper]
  exact (upper_bounds hl).2

namespace Board
variable {B : Board n} {ε : ℚ} {θ : Trim n} {T : Finset (Fin n)} {z : ℚ}

def inputs (B : Board n) := univ.filter fun i => B.input i

def fee (B : Board n) (T : Finset (Fin n)) :=
  (∑ i ∈ B.inputs, upper (gate i)) - ∑ i ∈ T, upper (nextFlat i)

def weights (B : Board n) (T : Finset (Fin n)) (z : ℚ) : Scale :=
  ⟨B.fee T,1 + ∑ k, B.slope true k,1 + ∑ k, B.slope false k,z⟩

def indices (B : Board n) (T : Finset (Fin n)) (z : ℚ) : Values n :=
  (B.weights T z).prices _ _

theorem identity (B : Board n) (T : Finset (Fin n)) (x : ℝ) :
    (B.fee T:ℝ)*x + (∑ i ∈ T, (upper (nextFlat i):ℝ)*x) -
      (∑ i ∈ B.inputs, (upper (gate i):ℝ)*x) = 0 := by
  rw [fee,← sum_mul,← sum_mul]
  push_cast;ring

theorem positive (hc : 2*T.card < B.inputs.card) :
    0 < B.fee T := by
  have hi := sum_le_sum (s := B.inputs) fun i _ => (upper_bounds (gate_lt i)).1
  have ht := sum_le_sum (s := T) fun i _ => after_le i
  rw [sum_const,nsmul_eq_mul] at hi ht
  have h : 2*(T.card:ℚ) < B.inputs.card := by exact_mod_cast hc
  unfold fee;linarith

theorem Valid.weights_valid (h : B.Valid) (hc : 2*T.card < B.inputs.card) (hz : 0 < z) :
    (B.weights T z).Valid :=
  ⟨positive hc,h.small.increase _,h.small.increase _,hz⟩

namespace Built
variable (h : B.Built ε θ)
include h

theorem slopes : (B.apparatus ε θ).slopes := h.valid.fits.priceslopes h.slow h.trim

theorem response (i) :
    (B.apparatus ε θ).mult (Node.ctrl i) = 1 + ∑ k, if ref i then -B.line i k else B.line i k := by
  rw [Hardware.mult_ctrl]
  exact congrArg _ (sum_congr rfl fun k _ => (h.valid.fits.admissible h.slow h.trim).slope_eq i k)

theorem high_inert (i) (hi : i ≤ D₀ (2*n) (memory n)) :
    (B.apparatus ε θ).mult (num.symm i) = 1 := by
  obtain ⟨x,rfl⟩ := num.surjective i
  rw [Equiv.symm_apply_apply]
  cases x with
  | ctrl j =>
    have he : ref j = true := (Hardware.ctrl_ref (p := memory n) _).mpr hi
    simp only [h.response,he,ite_true,sum_neg_distrib,B.sum_zero j he,neg_zero,add_zero]
  | _ => simp [Hardware.mult,Hardware.response]

theorem tied (hc : 2*T.card < B.inputs.card) (hz : 0 < z) :
    (B.weights T z).Tied (B.apparatus ε θ) := by
  refine ⟨h.valid.weights_valid hc hz,h.legal,h.slopes,?_,?_,h.high_inert⟩ <;>
    simp [h.response,weights]

theorem realize (hc : 2*T.card < B.inputs.card) (hz : 0 < z) :
    let A := B.apparatus ε θ
    let v := B.indices T z
    (A.arm v).good ∧ (A.arm v).real.bounded ∧ ∀ i, (A.arm v).real.index i = v i :=
  h.legal.realize h.slopes ((h.tied hc hz).numbers.strict ..)

end Built
end Board
end Competing.Calendar
