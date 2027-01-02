module
public import Solutions.Signal.Clip

/-! Reconstruct states from the actual allocation history. The forgotten part is exactly the mean baseline after one memory. -/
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

variable {z : ℕ → Space n} {u s : ℕ}
local notation "Y'" => Hardware.y H q ∘ z
local notation "S" => Calendar.span n

def impactSize (A : Hardware m p) := ∑ k, ∑ i, ‖A.impulse i k‖

def noiseSize (h : A.Legal) :=
  ∑ k ∈ range (p+2), ‖LinearMap.toContinuousLinearMap (h.Q.forward^k)‖

theorem size_pos (h : A.Legal) : 0 ≤ impactSize A ∧ 0 ≤ noiseSize h :=
  ⟨sum_nonneg fun _ _ => sum_nonneg fun _ _ => norm_nonneg _,sum_nonneg fun _ _ => norm_nonneg _⟩

theorem noise_bound (h : A.Legal) {f : ℕ → V (size m p)}
    (he : ∀ u, t ≤ u+(p+1) → u ≤ t → ‖f u‖ ≤ η) :
    ‖h.noise f t‖ ≤ noiseSize h * η := by
  rw [Hardware.Legal.noise,noiseSize,sum_mul]
  refine (norm_sum_le ..).trans (sum_le_sum fun k hk => ?_)
  rw [mem_range] at hk
  exact ((LinearMap.toContinuousLinearMap (h.Q.forward^k)).le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (he (t-k) (by omega) (by omega)) (norm_nonneg _))

theorem history_bound (A : Hardware m p) {f g : ℕ → Ctrl m → ℝ} (ht : p+1 ≤ t)
    (hc : ∀ u, t ≤ u+(p+1) → u < t → ∀ i, |f u i-g u i| ≤ η) :
    ‖A.history f t-A.history g t‖ ≤ impactSize A * η := by
  rw [Hardware.history,Hardware.history,← sum_sub_distrib,impactSize,sum_mul]
  refine (norm_sum_le ..).trans (sum_le_sum fun k _ => ?_)
  rw [Hardware.impact,Hardware.impact,← sum_sub_distrib,sum_mul]
  refine (norm_sum_le ..).trans (sum_le_sum fun i _ => ?_)
  rw [← sub_smul,norm_smul,Real.norm_eq_abs,mul_comm]
  have hk : k.val < p+1 := k.isLt
  exact mul_le_mul_of_nonneg_left (hc _ (by omega) (by omega) i) (norm_nonneg _)

theorem Path.rebuild (h : Path B ε θ q x e) (ht : S < t) :
    x t = (H).π + (H).history (usage q ∘ x) t + h.built.legal.noise e t := by
  have hw : memory n + 2 ≤ t := by rw [span_eq] at ht;omega
  apply h.built.legal.lift hw (h.simplex _)
  intro u _ _
  rw [h.evolve,h.built.legal.fluid];rfl

theorem Path.variation (h : Path B ε θ q x e) (hz : Path B ε θ q z 0)
    {r : ℝ} (ht : S < t) (he : ∀ u, t ≤ u+S → u ≤ t → ‖e u‖ ≤ η)
    (hc : ∀ u, t ≤ u+S → u < t → ∀ i, |usage q (x u) i-usage q (z u) i| ≤ r) :
    ‖x t-z t‖ ≤ impactSize H * r + noiseSize h.built.legal * η := by
  have hh : (H).history (usage q ∘ x) t - (H).history (usage q ∘ z) t +
      h.built.legal.noise e t = x t-z t := by
    rw [h.rebuild ht,hz.rebuild ht]
    simp only [Hardware.Legal.noise,Pi.zero_apply,map_zero,sum_const_zero];abel
  rw [← hh]
  refine (norm_add_le ..).trans (add_le_add (history_bound _ ?_ ?_) (noise_bound _ ?_))
  · rw [span_eq] at ht;omega
  · rw [span_eq] at hc
    exact hc
  rw [span_eq] at he
  exact he

end Signal
end Competing
