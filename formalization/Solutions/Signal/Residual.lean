module
public import Solutions.Signal.Ball

/-! Local nominal preclip errors under a prescribed reservoir shift. Only the current prescribed shift enters the nominal equation. -/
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
def activity (y : ℕ → ℝ) (t : ℕ) := read (-y t)

def allowance (B : Board n) (ε : ℚ) (θ : Trim n) :=
  (((Calendar.span n:ℝ)*factor (2*n)) + feeScan (B.apparatus ε θ)) / (ε:ℝ)

local notation "O" => activity Y
namespace Path
variable (h : Path B ε θ q x e)
include h

theorem pos : 0 < (ε:ℝ) := h.built.legal.eps_real

theorem widths_close (ht : 0 < t) {c : ℝ} (hv : Ball (e t) c η) (j : Pos n) :
    |(s₀) t j-B.w j| ≤ η/(ε:ℝ) := by
  rw [h.measured ht,add_sub_cancel_left,abs_div,abs_of_pos h.pos]
  exact div_le_div_of_nonneg_right (hv.width_error _) h.pos.le

theorem day (ht : 0 < t) {c : ℝ} (hv : Ball (e t) c η) (k : Step n) :
    |(H).responseAt k q (x t) - ((H).φ k ((O) t) + (H).ψ k ((Y) t))| ≤
      factor (2*n)*(η/(ε:ℝ)) := by
  have hw : ∀ j, |(H).measured (x t) j-(H).w j| ≤ η/(ε:ℝ) := h.widths_close ht hv
  have hg : ∀ j, |(H).g k j| ≤ 1 := by
    intro j
    rw [Hardware.g,show (H).line j k = B.line j k from h.admissible.line_eq j k,← Rat.cast_abs]
    exact_mod_cast (show |B.line j k| ≤ 1 by linarith [h.built.valid.bound j k])
  unfold activity Calendar.read
  rw [h.built.legal.φ_clip]
  exact response_close hw hg _

theorem residual (ht : Calendar.span n < t) (hc : Local e d η t) :
    |B.residual ((H).β q) O Y t - d t/ε| ≤ allowance B ε θ * η := by
  have hs : memory n+2 ≤ t := by rw [span_eq] at ht;omega
  have hh : |(∑ k : Step n, (H).responseAt k q (x (back t k))) - (H).delayed O Y t| ≤
      (Calendar.span n:ℝ)*(factor (2*n)*(η/(ε:ℝ))) := by
    rw [Hardware.delayed]
    have hw (k : Step n) (_ : k ∈ univ) := by
      have hk := back_bounds t k ht.le
      exact h.day (by omega : 0 < back t k) (hc (back t k) (by omega) (by omega)) k
    rw [← sum_sub_distrib]
    exact (abs_sum_le_sum_abs ..).trans ((sum_le_sum hw).trans_eq
      (by rw [sum_const,nsmul_eq_mul,card_univ,span_card]))
  have hz : |scan (2*n) (memory n) (h.built.legal.noise e t)/ε - d t/ε| ≤
      feeScan H * η / ε := by
    rw [← sub_div,abs_div,abs_of_pos h.pos]
    exact div_le_div_of_nonneg_right (h.scan_noise ht.le hc) h.pos.le
  rw [Board.residual,← h.built.delayed (v := O) (fun _ => read_le _) Y q]
  have he : (Y) t = ((H).offset (Q).excess:ℝ) - (H).β q +
      (∑ k : Step n, (H).responseAt k q (x (back t k))) +
      scan (2*n) (memory n) (h.built.legal.noise e t)/ε :=
    h.built.legal.measured_delay (e := e) (v := 0) h.built.balanced hs h.simplex
      (fun u _ _ => h.evolve u)
  rw [he,allowance,abs_le]
  simp only [div_eq_mul_inv] at hh hz ⊢
  constructor <;> linarith only [(abs_le.mp hh).1,(abs_le.mp hh).2,(abs_le.mp hz).1,(abs_le.mp hz).2]
end Path

end Signal
end Competing
