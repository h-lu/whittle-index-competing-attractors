module
public import Solutions.Signal.Full
public import Solutions.Innovation.Drift

/-! Reservoir shifts have no delayed or controller-width component. A bound on the remaining norm controls every tested discrepancy. -/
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

open Mass Innovation
variable {c η : ℝ}

def fee (f : Node m p → ℚ) : ℝ := ∑ i, |(f i:ℝ)|
theorem fee_nonneg (f : Node m p → ℚ) : 0 ≤ fee f :=
  sum_nonneg fun _ _ => abs_nonneg _

theorem measured_pair (f : Node m p → ℚ) (hv : ‖v‖ ≤ η) : |pair v f| ≤ fee f * η := by
  rw [eval,fee,sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  rw [abs_mul,mul_comm]
  exact mul_le_mul_of_nonneg_left ((abs_coord v _).trans hv) (abs_nonneg _)

def Ball (v : V (size m p)) (c η : ℝ) := ‖v - c • jump m p‖ ≤ η

theorem Ball.zero (hv : ‖v‖ ≤ η) : Ball v 0 η := by simpa [Ball]

theorem Ball.pair_error (hv : Ball v c η) (f : Node m p → ℚ) :
    |pair v f - c * ((f (pool true):ℝ)-f (pool false))| ≤ fee f * η := by
  have hh := measured_pair f hv
  rw [pair,map_sub,map_smul,project_jump,smul_eq_mul,Innovation.increment] at hh
  exact hh

theorem Ball.scan_error (hv : Ball v c η) :
    |scan m p v - c| ≤ fee (readTest : Node m p → ℚ) * η := by
  simpa [scan_pair,readTest,above] using hv.pair_error readTest

theorem Ball.late_error (hv : Ball v c η) (A : Hardware m p) (k : Age p) :
    |pair v (late A k)| ≤ fee (late A k) * η := by
  simpa [pool_late] using hv.pair_error (late A k)

theorem Ball.width_error (hv : Ball v c η) (j : Ctrl m) :
    |widths v j| ≤ η := by
  have hh := (abs_coord (v-c • jump m p) (num (ctrl j)) ).trans hv
  simpa [jump,widths,Memory.place] using hh


open Calendar Mass
variable {B : Board n} {ε : ℚ} {θ : Trim n} {w : Bool → Fin n → ℚ} {a : Bool}
local notation "nn" => 2*n
local notation "L" => period n
local notation "H" => B.apparatus ε θ
local notation "Q" => B.table.make ε θ
local notation "D" => Node (2*n) (memory n)
local notation "Vn" => V (size (2*n) (memory n))

variable {e : ℕ → V (size (2*n) (memory n))} {l T : ℕ} {η : ℝ}

variable {x : ℕ → Space n} {q : ℝ} {i : Fin n} {k : Step n}
local notation "Y" => Hardware.y H q ∘ x
local notation "s₀" => Hardware.measured H ∘ x
local notation "Z" => inputs B ε θ q x
local notation "X" => readings B ε θ q x

variable {d : ℕ → ℝ}

def Local (e : ℕ → Space n) (d : ℕ → ℝ) (η : ℝ) (t : ℕ) :=
  ∀ u, u ≤ t → t ≤ u + Calendar.span n → Ball (e u) (d u) η

def feeScan (A : Hardware m p) :=
  fee (readTest : Node m p → ℚ) + ∑ k : Age p, fee (late A k)

theorem Path.scan_noise (h : Path B ε θ q x e) (ht : Calendar.span n ≤ t)
    (hc : Local e d η t) :
    |scan (2*n) (memory n) (h.built.legal.noise e t) - d t| ≤ feeScan H * η := by
  rw [h.noise,add_sub_right_comm,feeScan,add_mul,sum_mul]
  refine (abs_add_le ..).trans (add_le_add ((hc t le_rfl (by omega)).scan_error)
    ((abs_sum_le_sum_abs ..).trans (sum_le_sum fun k _ => ?_)))
  have hh := back_bounds t k ht
  rw [ticks,scan_late h.built.legal (h.mass _)]
  exact (hc _ (by omega) (by omega)).late_error _ _

end Signal
end Competing
