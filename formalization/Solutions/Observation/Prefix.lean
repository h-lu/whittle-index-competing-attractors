module
public import Solutions.Observation.Live

/-! The initial finite prefix, controller shifts and terminal lags cost a constant times the innovation tolerance. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Function
open scoped Classical
namespace Competing

open Memory Function
namespace Calendar
open Logic Logic.Gate
namespace Relay
variable {I : Type} [Fintype I] {U : Logic.Table I} {n s t k l r u a b j T : ℕ}
  {w δ : ℚ} {β η : ℝ} {y : ℕ → ℝ} {i : Fin U.circuit.n}
  {g : Gate I}

local notation "C" => U.circuit
local notation "nn" => U.circuit.n
local notation "B" => U.circuit.layout.board w δ
local notation "L" => period nn
local notation "H" => half nn
local notation "S" => span nn
local notation "D" => (δ:ℝ)
local notation "v" => Signal.activity y
local notation "G" => Board.gates B y
local notation "O" => rows G

local notation "F" => Fin U.circuit.n → ℝ
local notation "Z" => fun t i => Board.raw B i (y (t+slot i.succ))
variable {p q z : Fin U.circuit.n → ℝ}

local notation "A" => fun j : ℕ => rows G (j*L)
local notation "Zₗ" => fun j : ℕ => pre U w δ y (j*L)
local notation "ℳ" => fun j : ℕ => Signal.activity y (j*L)
local notation "Δ" => fun j : ℕ => disturbance U w δ β y (j*L)

variable {ε : ℚ} {θ : Trim U.circuit.n} {q₀ τ : ℝ} {m : ℕ}
  {x e : ℕ → Space U.circuit.n} {d : Bool}
local notation "Ω₀" => Board.apparatus B ε θ
local notation "β₀" => Hardware.β Ω₀ q₀
local notation "Dₜ" => Signal.readings B ε θ q₀ x
local notation "Aₜ" => fun k : ℕ => rows Dₜ (k*L)

variable {c : Bool} {u₁ : ℝ}
local notation "ρ₀" => ((ε:ℝ)*w)⁻¹
local notation "K" => settledFrom δ r
local notation "W" => fun j d => ((ε:ℝ)*w)⁻¹ * Signal.running B ε θ U.coeff d e (j+1)
local notation "R" => (U.R:ℝ)
local notation "uₖ" => fun k d => Signal.u U d ((A) k)
local notation "tₖ" => fun k d => tval U ((A) k) d

def initialFee (U : Logic.Table I) (w δ ε : ℚ) (θ : Trim U.circuit.n) (r : ℕ) (c : Bool) :=
  ∑ i ∈ range ((settledFrom δ r + 1)*period U.circuit.n),
    Signal.fee (p := memory U.circuit.n) ((U.projection w δ).row ((U.circuit.layout.board w δ).apparatus ε θ).ρ c (i+1))

def prefixFee (U : Logic.Table I) (w δ ε : ℚ) (θ : Trim U.circuit.n) (r : ℕ) :=
  4 + 2*(settledFrom δ r:ℝ) +
    ((ε:ℝ)*w)⁻¹ * (∑ c : Bool, (initialFee U w δ ε θ r c +
      2 * |Signal.edgeFee (U.circuit.layout.board w δ) ε θ U.coeff c|))

theorem start_cost (h : Signal.Path B ε θ q₀ x e) (hk : k ≤ K)
    (hv : ∀ i, i ≤ (k+1)*L → ‖e i‖ ≤ η) :
    |(W) k d| + 2*ρ₀*|Signal.edgeFee B ε θ U.coeff d| *η ≤ (prefixFee U w δ ε θ r - (4+2*(K:ℝ)))*η := by
  have hp : 0 < (ε:ℝ) := h.pos
  have hw : 0 < (w:ℝ) := h.built.valid.lam
  have he := (norm_nonneg _).trans (hv 0 (by omega))
  have ht (c) : 0 ≤ initialFee U w δ ε θ r c := sum_nonneg fun _ _ => Signal.fee_nonneg _
  have hh : |Signal.running B ε θ U.coeff d e (k+1)| ≤ initialFee U w δ ε θ r d * η := by
    rw [Signal.running,initialFee,sum_mul]
    apply (abs_sum_le_sum_abs ..).trans
    refine le_trans (sum_le_sum fun i hi => Signal.measured_pair _
      (hv (i+1) (mem_range.mp hi))) ?_
    refine sum_le_sum_of_subset_of_nonneg
      (range_mono (Nat.mul_le_mul_right _ (Nat.succ_le_succ hk))) ?_
    exact fun _ _ _ => mul_nonneg (Signal.fee_nonneg _) he
  have h₁ : 0 ≤ ρ₀ := by positivity
  dsimp only
  rw [abs_mul,abs_of_nonneg h₁,prefixFee,add_sub_cancel_left]
  rw [show ∀ x : ℝ, 2*ρ₀*x*η = ρ₀*(2*x*η) from by intro;ring,← mul_add,mul_assoc ρ₀]
  apply mul_le_mul_of_nonneg_left _ h₁
  refine (add_le_add_left hh _).trans ?_
  rw [← add_mul]
  apply mul_le_mul_of_nonneg_right _ he
  exact single_le_sum (f := fun c => initialFee U w δ ε θ r c +
    2 * |Signal.edgeFee B ε θ U.coeff c|) (fun c _ => add_nonneg (ht c) (by positivity)) (mem_univ d)

namespace Measured
variable (h : Measured U w δ ε θ q₀ y x e T η)
    (f : Prefix U w δ (((U.circuit.layout.board w δ).apparatus ε θ).β q₀) y T a b η m)
include h f


theorem centered (hk : K ≤ k) (hu : k ≤ m) (hm : Margin η b)
    (hv : ∀ i, i ≤ (b+1)*L → ‖e i‖ ≤ η) (d : Bool) :
    |(uₖ) k d - (W) k d| ≤ prefixFee U w δ ε θ r *η := by
  have hb := hu.trans f.within
  have hs : 6000 ≤ K := by have := settled_after δ r;have := f.early;have := f.late;omega
  have hp : 0 < (ε:ℝ) := h.path.pos
  have hw : 0 < (w:ℝ) := h.path.built.valid.lam
  have hz : 0 ≤ ρ₀ := by positivity
  have he := f.pos
  have hh : |(uₖ) K d| ≤ 2*((K:ℝ)*η) := (f.twins hs (hk.trans hu) d).1.mean
  have hs' := start_cost (d := d) h.path (le_refl K)
    (fun i hi => hv i (hi.trans (Nat.mul_le_mul_right _ (Nat.succ_le_succ (hk.trans hb)))))
  dsimp only at hs'
  rw [abs_mul,abs_of_nonneg hz] at hs'
  have ha := Signal.prefix_error (a := d) h.path hk
    (fun i hi => hv i (hi.trans (Nat.mul_le_mul_right _ (Nat.succ_le_succ hb)))) (by
      rintro (_|j) hj hl
      · omega
      apply h.live f (by omega : K ≤ j) (by omega)
      exact hm.earlier he.le (by omega))
  have hc := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (le_abs_self (Signal.edgeFee B ε θ U.coeff d)) (show 0 ≤ 2*ρ₀ by positivity)) he.le
  have h₁ := abs_le.mp (h.nominal f (by omega) hu d)
  have h₂ := abs_le.mp (h.nominal f (by omega : 0 < K) (hk.trans hu) d)
  have ht := abs_le.mp hh
  have hd : |Signal.u U d ((Aₜ) K)| ≤ 2*((K:ℝ)*η)+2*η := by
    rw [abs_le];constructor <;> linarith only [h₂.1,h₂.2,ht.1,ht.2]
  rw [abs_le]
  constructor <;> linarith only [h₁.1,h₁.2,hs',hc,hd,(abs_le.mp ha).1,(abs_le.mp ha).2]

end Measured

end Relay
end Calendar
end Competing
