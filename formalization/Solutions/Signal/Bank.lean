module
public import Solutions.Signal.Detector
public import Solutions.Gaussian.Triangle

/-! Organize the filtered errors either at receiver slots or by the dates at which their innovations enter. -/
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

def filtered (B : Board n) (ε : ℚ) (θ : Trim n) (e : ℕ → Vn) (j : Fin n) (t : ℕ) :=
  pair (e t) (now j) +
    ∑ k : Step n, pair (e (t-ticks k)) (past B ε θ (t-ticks k) k)

def bank (B : Board n) (ε : ℚ) (θ : Trim n) (w : Bool → Fin n → ℚ) (a : Bool)
    (e : ℕ → Vn) (l : ℕ) :=
  ∑ j, (w a j:ℝ) * filtered B ε θ e j (l*period n + stamp j)

def received (B : Board n) (ε : ℚ) (θ : Trim n) (w : Bool → Fin n → ℚ) (a : Bool)
    (e : ℕ → Vn) (t : ℕ) :=
  pair (e t) (current w a t) +
    ∑ k : Step n, (sampleAt (w a) t:ℝ) * pair (e (t-ticks k)) (past B ε θ (t-ticks k) k)

def sent (B : Board n) (ε : ℚ) (θ : Trim n) (w : Bool → Fin n → ℚ) (a : Bool)
    (e : ℕ → Vn) (t : ℕ) :=
  pair (e t) ((Calendar.seen w B).row (B.apparatus ε θ).ρ a t)

theorem send (h : (Q).Admissible) (t : ℕ) :
    sent B ε θ w a e t =
      pair (e t) (current w a t) +
      ∑ k : Step n, (sampleAt (w a) (t+ticks k):ℝ) * pair (e t) (past B ε θ t k) := by
  rw [sent,funext (detector h w a t),plus,sum _ _ (fun k x =>
    sampleAt (w a) (t+ticks k)*past B ε θ t k x)]
  simp only [times]

theorem over_slots {I : Type} [Fintype I] (u : I → Fin n → ℚ) (i : I)
    (F : ℕ → ℝ) (l : ℕ) :
    (∑ r ∈ range (period n), (sampleAt (u i) (l*period n+r):ℝ)*F (l*period n+r)) =
      ∑ j, (u i j:ℝ) * F (l*period n+stamp j) := by
  simp only [sampleAt,show ∀ r, (l*period n+r)%period n = r%period n from fun _ => by simp,Rat.cast_sum,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_eq_single (stamp j)]
  · simp [Nat.mod_eq_of_lt (phase_lt j)]
  · intro r hr hn
    rw [Nat.mod_eq_of_lt (mem_range.mp hr),ite_eq_right hn.symm,Rat.cast_zero,zero_mul]
  exact fun hn => (hn (mem_range.mpr (phase_lt j))).elim

theorem block (l : ℕ) :
    (∑ r ∈ range L, received B ε θ w a e (l*L+r)) = bank B ε θ w a e l := by
  simp only [received,bank,filtered,mul_add,sum_add_distrib]
  congr 1
  · simp only [eval,current,mul_sum]
    rw [sum_comm,sum_comm (f := fun j i => (w a j:ℝ) * (e (l*L+stamp j) (num i) * (now j i:ℝ)))]
    refine sum_congr rfl fun i _ => ?_
    have he := over_slots (fun a j => w a j * now j i) a (fun t => e t (num i)) l
    simpa only [Rat.cast_mul,mul_comm,mul_assoc,mul_left_comm] using he
  simp only [mul_sum]
  rw [sum_comm,sum_comm (s := univ) (t := univ) (f := fun j k =>
    (w a j:ℝ) * pair (e (l*L + stamp j - ticks k)) (past B ε θ _ k))]
  exact sum_congr rfl fun k _ => over_slots w a
    (fun t => pair (e (t-ticks k)) (past B ε θ (t-ticks k) k)) l

theorem boundary (l : ℕ) : received B ε θ w a e (l*L) = 0 := by
  have he (z : Fin n → ℚ) : sampleAt z (l*L) = 0 := by
    simp [sampleAt,show ∀ i : Fin n, stamp i ≠ 0 from fun i => (slot_pos i).ne']
  simp only [received,eval,current,he,Rat.cast_zero,mul_zero,zero_mul,sum_const_zero,add_zero]

theorem received_sum (l : ℕ) :
    (∑ t ∈ range (l*L), received B ε θ w a e (t+1)) =
      ∑ j ∈ range l, bank B ε θ w a e j := by
  let f := received B ε θ w a e
  have he := sum_range_succ' f (l*L)
  rw [sum_range_succ,show f (l*L) = 0 from boundary _,show f 0 = 0 by
      simpa only [zero_mul] using (show f (0*L) = 0 from boundary _),add_zero,add_zero] at he
  rw [← show (∑ i ∈ range (l*L), f i) = _ from he,Innovation.blocks]
  exact sum_congr rfl fun j _ => block _

end Signal
end Competing
