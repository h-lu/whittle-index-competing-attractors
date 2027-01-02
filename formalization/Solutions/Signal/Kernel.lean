module
public import Solutions.Signal.Linear
public import Solutions.Detector.Phase

/-! Current prefix and positive-lag rows, including the two fluctuating lower-controller masses. -/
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

theorem minus (v : V (size m p)) (f g : Node m p → ℚ) :
    pair v (fun x => f x - g x) = pair v f - pair v g := by
  simp only [eval,Rat.cast_sub,mul_sub,sum_sub_distrib]

def now (j : Fin n) (x : Node (2*n) (memory n)) :=
  Memory.centered x - ∑ i ∈ Ioc (gate j) (d0 (2*n)), flag (ctrl i) x

theorem now_eq {z : V (size (2*n) (memory n))} (hz : mass z = 0) (j : Fin n) :
    pair z (now j) = scan (2*n) (memory n) z - Memory.tail (widths z) (gate j) := by
  unfold now Memory.centered
  rw [minus,minus,scan_pair,constant,hz,zero_mul,sub_zero,
    sum _ z (fun i => flag (ctrl i))]
  simp only [flag_eq,Memory.tail,widths,Memory.place]

theorem now_ctrl (j : Fin n) (i : Pos n) :
    now j (ctrl i) = (if i ≤ gate j then 1 else 0)-1/2 := by
  simp only [now,Memory.centered,readTest,above,ref,decide_eq_true_eq,flag,Node.ctrl.injEq,
    sum_ite_eq',mem_Ioc]
  by_cases hi : i ≤ gate j
  · simp [hi,hi.trans (gate_lt j).le,not_lt.mpr hi]
  have hl := lt_of_not_ge hi
  by_cases hh : i ≤ d0 (2*n) <;> norm_num [hi,hl,hh]

def extra (B : Board n) (t : ℕ) (k : Step n) (x : Node (2*n) (memory n)) :=
  if t % period n = 0 then B.line (c1 (2*n)) k * flag (ctrl (c1 (2*n))) x +
    B.line (c2 (2*n)) k * flag (ctrl (c2 (2*n))) x else 0

def past (B : Board n) (ε : ℚ) (θ : Trim n) (t) (k : Step n) (x : Node (2*n) (memory n)) :=
  late (B.apparatus ε θ) k x + extra B t k x

theorem extra_ctrl (B : Board n) (t) (k : Step n) (i : Pos n) :
    extra B t k (ctrl i) =
      if ref i then 0 else if t % period n = 0 then B.line i k else 0 := by
  have h₁ : c1 (2*n) ≠ c2 (2*n) := fun he => two_ne_one _ he.symm
  by_cases hi : ref i = false
  · rcases ref_iff.mp hi with rfl|rfl <;> simp [extra,flag,h₁,h₁.symm,hi]
  have hh := mt ref_iff.mpr hi
  push Not at hh
  simp [extra,flag,Ne.symm hh.1,Ne.symm hh.2,Bool.eq_true_of_not_eq_false hi]

theorem past_eq (h : (Q).Admissible) {z : V (size (2*n) (memory n))} (hz : mass z = 0) (t)
    (k : Step n) :
    pair z (past B ε θ t k) = scan (2*n) (memory n) ((h.legal.Q.forward^ticks k) z) +
      if t % L = 0 then (B.line (c1 (2*n)) k:ℝ) * widths z (c1 (2*n)) +
        (B.line (c2 (2*n)) k:ℝ) * widths z (c2 (2*n)) else 0 := by
  unfold past
  rw [plus,ticks,scan_late h.legal hz]
  unfold Board.apparatus
  apply congrArg (_ + ·)
  unfold extra
  split
  · simp only [plus,times,flag_eq,widths,Memory.place]
  · simp only [constant,mul_zero,Rat.cast_zero]

end Signal
end Competing
