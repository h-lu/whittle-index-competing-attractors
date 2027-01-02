module
public import Solutions.Signal.Bank

/-! Moving errors from their arrival dates to their receiver dates leaves only a bounded number of endpoints, uniformly in the observation horizon. -/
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

theorem lagged {f : ℕ → ℝ} {K : ℝ} (hf : f 0 = 0) (hb : ∀ i, i ≤ T → |f i| ≤ K) (r : ℕ) :
    |(∑ i ∈ range T, f (i+1-r)) - ∑ i ∈ range T, f (i+1)| ≤ r*K := by
  induction r with
  | zero => simp
  | succ r ih =>
    have he := sum_range_succ' (fun i => f (i-r)) T
    rw [sum_range_succ,Nat.zero_sub,hf,add_zero] at he
    simp only [Nat.add_sub_add_right,Nat.cast_succ,add_mul,one_mul]
    rw [← he] at ih
    have hh := hb (T-r) (Nat.sub_le ..)
    rw [abs_le] at ih hh ⊢
    constructor <;> linarith

def parcel (B : Board n) (ε : ℚ) (θ : Trim n) (w : Bool → Fin n → ℚ) (a : Bool)
    (e : ℕ → Vn) (k : Step n) (t : ℕ) :=
  (sampleAt (w a) (t+ticks k):ℝ) * pair (e t) (past B ε θ t k)

@[simp] theorem pair_zero (f : Node m p → ℚ) : pair 0 f = 0 := by simp [pair]

theorem receive (he : e 0 = 0) (t) :
    received B ε θ w a e t =
      pair (e t) (current w a t) +
      ∑ k : Step n, parcel B ε θ w a e k (t-ticks k) := by
  rw [received]
  apply congrArg (_ + ·)
  refine sum_congr rfl fun k _ => ?_
  unfold parcel
  rcases le_total (ticks k) t with hk|hk
  · rw [Nat.sub_add_cancel hk]
  rw [Nat.sub_eq_zero_of_le hk,he,pair_zero,mul_zero,mul_zero]

def tailSize (B : Board n) (ε : ℚ) (θ : Trim n) (w : Bool → Fin n → ℚ)
    (a : Bool) (k : Step n) (t : ℕ) :=
  |(sampleAt (w a) (t+ticks k):ℝ)| * ∑ j, |(past B ε θ t k j:ℝ)|

def edgeFee (B : Board n) (ε : ℚ) (θ : Trim n) (w : Bool → Fin n → ℚ) (a : Bool) :=
  ∑ k : Step n, ticks k * ∑ t ∈ range (period n), tailSize B ε θ w a k t

theorem bound_parcel (k : Step n) (t) (ht : ‖e t‖ ≤ η) :
    |parcel B ε θ w a e k t| ≤
      (∑ i ∈ range L, tailSize B ε θ w a k i) * η := by
  have hp := (norm_nonneg _).trans ht
  have hs : tailSize B ε θ w a k t = tailSize B ε θ w a k (t%L) := by
    have hm := (Nat.mod_modEq t L).symm
    simp only [tailSize,sample_mod (w a) _ _ (hm.add_right (ticks k)),past,extra,Nat.mod_mod]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (hs.trans_le (single_le_sum (f := tailSize B ε θ w a k) (fun i _ => by
      unfold tailSize;positivity) (mem_range.mpr (Nat.mod_lt t (length_pos n))))) hp)
  rw [parcel,abs_mul,tailSize,mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  rw [eval,sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  rw [abs_mul,mul_comm]
  exact mul_le_mul_of_nonneg_left ((abs_coord (e t) _).trans ht) (abs_nonneg _)

theorem boundary_error (h : (Q).Admissible) (he : e 0 = 0) (l : ℕ)
    (hb : ∀ i, i ≤ l*L → ‖e i‖ ≤ η) :
    |(∑ j ∈ range l, bank B ε θ w a e j) -
      ∑ i ∈ range (l*L), sent B ε θ w a e (i+1)| ≤ edgeFee B ε θ w a * η := by
  have hh (t) : sent B ε θ w a e t = pair (e t) (current w a t) +
      ∑ k : Step n, parcel B ε θ w a e k t := send h t
  rw [← received_sum,edgeFee,sum_mul]
  simp only [receive he,hh,sum_add_distrib,add_sub_add_left_eq_sub]
  rw [sum_comm,sum_comm (s := range (l*L))]
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => ?_)
  rw [mul_assoc]
  exact lagged (f := parcel B ε θ w a e k) (by simp [parcel,he])
    (fun i hi => bound_parcel k i (hb i hi)) (ticks k)

end Signal
end Competing
