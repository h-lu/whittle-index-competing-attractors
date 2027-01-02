module
public import Solutions.Signal.Increment

/-! Telescoping the exact increments from an arbitrary starting period and estimating both ends after regrouping by innovation date. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Function
open scoped Classical
namespace Competing

open Memory Memory.Node Colony
open Empirical Calibration
namespace Signal
variable {m p n : ℕ} {P : Plan m p} {A : Hardware m p}
variable {v : V (size m p)} {b : Budget} {t : ℕ}

open Calendar Calendar.Logic Calendar.Logic.Gate
variable {I : Type} [Fintype I] {U : Logic.Table I} {j j' : Fin U.circuit.n}
  {g : Gate I} {a d : Bool}
local notation "C" => U.circuit
local notation "M" => U.circuit.n
local notation "F" => Fin U.circuit.n → ℝ

variable {w δ ε : ℚ} {θ : Trim U.circuit.n} {q : ℝ}
  {x e : ℕ → Space U.circuit.n} {l r : ℕ}
local notation "L" => period U.circuit.n
local notation "B" => U.circuit.layout.board w δ
local notation "H" => Board.apparatus B ε θ
local notation "Z" => inputs B ε θ q x
local notation "X" => readings B ε θ q x
local notation "Vₗ" => fun k : ℕ => rows X (k*L)
local notation "Eₗ" => fun k : ℕ => bank B ε θ U.coeff a e k / ((ε:ℝ)*w)

def running (B' : Board n) (ε : ℚ) (θ : Trim n) (w : Bool → Fin n → ℚ)
    (a : Bool) (e : ℕ → Space n) (l : ℕ) :=
  ∑ i ∈ range (l * period n), sent B' ε θ w a e (i+1)

theorem telescope (h : Path B ε θ q x e) (hl : r ≤ l)
    (hr : ∀ k, r < k → k ≤ l → Live U w δ ε θ q x k a) :
    u U a ((Vₗ) l) - u U a ((Vₗ) r) =
      (∑ i ∈ range (l+1), (Eₗ) i) - ∑ i ∈ range (r+1), (Eₗ) i := by
  induction l, hl using Nat.le_induction with
  | base => rw [sub_self,sub_self]
  | succ l hl ih =>
    have hh := ih fun k hk hu => hr k hk (by omega)
    rw [increment h (hr (l+1) (by omega) le_rfl),sum_range_succ]
    linarith only [hh]

local notation "R" => running B ε θ U.coeff a e
local notation "m₀" => ((ε:ℝ)*w)⁻¹

theorem prefix_error (h : Path B ε θ q x e) {η : ℝ} (hl : r ≤ l)
    (hb : ∀ i, i ≤ (l+1)*L → ‖e i‖ ≤ η)
    (hr : ∀ k, r < k → k ≤ l → Live U w δ ε θ q x k a) :
    |u U a ((Vₗ) l) - m₀ * R (l+1)| ≤
      |u U a ((Vₗ) r)| + m₀ * |R (r+1)| + 2*m₀*edgeFee B ε θ U.coeff a*η := by
  have he := telescope h hl hr
  have hp : 0 < (ε:ℝ) := h.built.legal.eps_real
  have hw : 0 < (w:ℝ) := h.built.valid.lam
  have hz : 0 ≤ m₀ := by positivity
  let S (k) := ∑ i ∈ range k, bank B ε θ U.coeff a e i
  have hh (k) (hk : k ≤ l) :
      |S (k+1)-R (k+1)| ≤ edgeFee B ε θ U.coeff a*η :=
    boundary_error h.admissible h.zero (k+1)
      (fun i hi => hb i (hi.trans (Nat.mul_le_mul_right _ (by omega))))
  have hf : u U a ((Vₗ) l) - u U a ((Vₗ) r) = m₀ * S (l+1) - m₀ * S (r+1) := by
    simpa only [← mul_sum,S,div_eq_inv_mul] using he
  rw [abs_le]
  have hu := abs_le.mp (hh l le_rfl)
  have hv := abs_le.mp (hh r hl)
  constructor <;> linarith only [hf,abs_le.mp (le_refl |u U a ((Vₗ) r)|),
    mul_le_mul_of_nonneg_left (le_abs_self (R (r+1))) hz,
    mul_le_mul_of_nonneg_left (neg_le_abs (R (r+1))) hz,
    mul_le_mul_of_nonneg_left hu.1 hz,mul_le_mul_of_nonneg_left hu.2 hz,
    mul_le_mul_of_nonneg_left hv.1 hz,mul_le_mul_of_nonneg_left hv.2 hz]

end Signal
end Competing
