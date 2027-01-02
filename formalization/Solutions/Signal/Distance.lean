module
public import Solutions.Signal.Rebuild

/-! Pass from close nominal gate histories to the entire empirical simplex vector. Inputs need agree on activity but controller widths may differ. -/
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

theorem parts_lip (f : Ctrl m → ℝ) (y z : ℝ) (i) :
    |parts f y i - parts f z i| ≤ |y-z| := by
  unfold parts
  split
  · simpa using (lipschitz (f i) (y-tail f i) (f i) (z-tail f i))
  refine (lipschitz ..).trans ?_
  rw [sub_self,abs_zero,sub_sub_sub_cancel_right,neg_sub_neg,abs_sub_comm z]
  exact max_le (abs_nonneg _) le_rfl

theorem base_eq (B : Board n) (β : ℝ) {f g : ℕ → ℝ}
    (h : ∀ k : Step n, f (back t k) = g (back t k)) : B.base f β t = B.base g β t := by
  simp only [Board.base,Board.loss,Calendar.mean,h]

theorem passive_bound (hv : B.Valid) {f g : ℕ → ℝ} (hp : 0 ≤ η)
    (he : ∀ k : Step n, ∀ i, |B.gates f (back t k) i-B.gates g (back t k) i| ≤ η) :
    |B.passive f t - B.passive g t| ≤ (B.lam:ℝ) * (Calendar.star n * η) := by
  rw [B.passive_eq,B.passive_eq,← mul_sub,abs_mul,abs_of_pos hv.lam]
  apply mul_le_mul_of_nonneg_left _ hv.lam.le
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hv.sum_slopes hp)
  rw [Board.emitted,Board.emitted,← sum_sub_distrib,Finset.sum_comm (f :=
    fun (i : Fin n) (k : Step n) => |(B.W.slope i k:ℝ)|),sum_mul]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun k _ => ?_)
  rw [← sum_sub_distrib,sum_mul]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun i _ => ?_)
  rw [← sub_mul,abs_mul,mul_comm]
  exact mul_le_mul_of_nonneg_left (he k i) (abs_nonneg _)

def sensitivity (B : Board n) (ε : ℚ) (θ : Trim n) :=
  (B.lam:ℝ)*Calendar.star n + |allowance B ε θ|

namespace Path
variable (h : Path B ε θ q x e) (hz : Path B ε θ q z 0)
include h hz

theorem scalar (ht : S < t) (he : ∀ u, t ≤ u+S → u ≤ t → ‖e u‖ ≤ η)
    (hv : ∀ k : Step n, activity Y (back t k) = activity Y' (back t k))
    (hg : ∀ k : Step n, ∀ i, |B.gates Y (back t k) i-B.gates Y' (back t k) i| ≤ η) :
    |(Y) t - (Y') t| ≤ sensitivity B ε θ * η := by
  have hp := (norm_nonneg _).trans (he t (by omega) le_rfl)
  have hw := h.residual (d := fun _ => 0) ht fun u hu hl => Ball.zero (he u hl hu)
  have hw' := hz.residual (η := 0) (d := fun _ => 0) ht fun _ _ _ => Ball.zero (by simp)
  rw [zero_div,sub_zero] at hw hw'
  rw [mul_zero,abs_nonpos_iff] at hw'
  have ha := base_eq B ((H).β q) hv
  have hh := passive_bound h.built.valid hp hg
  rw [Board.residual] at hw hw'
  rw [ha] at hw
  rw [abs_le,sensitivity]
  constructor <;> linarith only [hw',(abs_le.mp hw).1,(abs_le.mp hw).2,
    (abs_le.mp hh).1,(abs_le.mp hh).2,mul_le_mul_of_nonneg_right (le_abs_self (allowance B ε θ)) hp]

theorem usage_bound (ht : S < t) (he : ∀ u, t ≤ u+S → u ≤ t → ‖e u‖ ≤ η)
    (hv : ∀ k : Step n, activity Y (back t k) = activity Y' (back t k))
    (hg : ∀ k : Step n, ∀ i, |B.gates Y (back t k) i-B.gates Y' (back t k) i| ≤ η)
    (i : Pos n) :
    |usage q (x t) i-usage q (z t) i| ≤ (((2*n:ℕ):ℝ)+3 + (ε:ℝ)*sensitivity B ε θ)*η := by
  have hh := h.scalar hz ht he hv hg
  have ha := h.widths_close (by omega : 0 < t) (Ball.zero (he t (by omega) le_rfl))
  have hw : (H).measured (z t) = B.w := by
    ext j
    simpa only [comp_apply,Pi.zero_apply,widths,PiLp.zero_apply,zero_div,add_zero]
      using hz.measured (by omega : 0 < t) j
  have hc := parts_close ha ((Y) t) i
  have hd := (parts_lip B.w ((Y) t) ((Y') t) i).trans hh
  rw [h.built.legal.amount q (h.simplex _),h.built.legal.amount q (hz.simplex _),hw,
    ← mul_sub,abs_mul,abs_of_pos h.built.legal.eps_real]
  refine le_trans (mul_le_mul_of_nonneg_left ((abs_sub_le ..).trans (add_le_add hc hd))
    h.built.legal.eps_real.le) ?_
  change (ε:ℝ)*_ ≤ _
  field_simp [h.pos.ne']
  exact le_of_eq (by ring)

end Path

def amplify (h : B.Built ε θ) :=
  impactSize H * (((2*n:ℕ):ℝ)+3 + (ε:ℝ)*sensitivity B ε θ) + noiseSize h.legal

theorem amplify_nonneg (h : B.Built ε θ) : 0 ≤ amplify h := by
  obtain ⟨ha,hb⟩ := size_pos h.legal
  have he : 0 < (ε:ℝ) := h.legal.eps_real
  have hs : 0 ≤ (Calendar.star n:ℝ) := Rat.cast_nonneg.mpr (star_nonneg _)
  have hl := h.valid.lam
  unfold amplify sensitivity;positivity

theorem Path.matching (h : Path B ε θ q x e) (hz : Path B ε θ q z 0)
    (ht : 2*S < t) (he : ∀ u, t ≤ u+2*S → u ≤ t → ‖e u‖ ≤ η)
    (hv : ∀ u, t ≤ u+2*S → u < t → activity Y u = activity Y' u)
    (hg : ∀ u, t ≤ u+2*S → u < t → ∀ i, |B.gates Y u i-B.gates Y' u i| ≤ η) :
    ‖x t-z t‖ ≤ amplify h.built * η := by
  rw [amplify,add_mul,mul_assoc]
  apply h.variation hz (by omega) (fun _ hu hl => he _ (by omega) hl)
  intro u hu hu' i
  apply h.usage_bound hz (by omega) (fun _ hu hl => he _ (by omega) (by omega)) _ _ i
  · intro k
    have := back_bounds u k (by omega)
    exact hv _ (by omega) (by omega)
  intro k
  have := back_bounds u k (by omega)
  exact hg _ (by omega) (by omega)

end Signal
end Competing
