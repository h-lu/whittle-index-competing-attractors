module
public import Solutions.Signal.Word

/-! The calibrated screen equals the complete bank of current and delayed tests at the innovation's own date. -/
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

theorem past_ctrl (h : (Q).Admissible) (t) (k : Step n) (i : Pos n) :
    past B ε θ t k (ctrl i) =
      if ref i then 0 else
        (if k ∈ samples n then B.table.α/2 else 0) +
          if t % period n = 0 then B.line i k else 0 := by
  unfold past Board.apparatus
  rw [ctrl_late h,extra_ctrl]
  by_cases hi : ref i = true
  · simp only [hi,ite_true,add_zero]
  simp only [hi]
  apply congrArg (· + _)
  dsimp only [Table.make,Plan.ρ]
  rw [Table.excess]
  change _ * (if k ∈ samples n then B.table.α/(2*(Q).ρ^(k.val+1)) else 0) = _
  split
  · have hp : 0 < 1-64*ε := h.survive
    dsimp only [Plan.ρ,Table.make];field_simp
  rw [mul_zero]

def current (w : Bool → Fin n → ℚ) (a : Bool) (t : ℕ) (x : Node (2*n) (memory n)) :=
  sampleAt (fun j => w a j * now j x) t

theorem current_plain {x : Node (2*n) (memory n)} (hx : ∀ i, x ≠ ctrl i) (w a t) :
    current w a t x = sampleAt (w a) t * Memory.centered x := by
  have he (j : Fin n) : now j x = Memory.centered x := by
    simp [now,flag,fun i => (hx i).symm]
  simp only [current,he,sampleAt,sum_mul,ite_mul,zero_mul]

theorem past_plain {x : Node (2*n) (memory n)} (hx : ∀ i, x ≠ ctrl i)
    (B : Board n) (ε θ t k) :
    past B ε θ t k x = late (B.apparatus ε θ) k x := by
  simp [past,extra,flag,fun i => (hx i).symm]

theorem detector (h : (Q).Admissible) (w : Bool → Fin n → ℚ) (a t) (x : D) :
    (Calendar.seen w B).row (H).ρ a t x =
      current w a t x +
        ∑ k : Step n, sampleAt (w a) (t+ticks k) * past B ε θ t k x := by
  by_cases hx : ∃ i, x = ctrl i
  · obtain ⟨i,rfl⟩ := hx
    simp only [Screen.row,Calendar.seen,current,now_ctrl,past_ctrl h]
  push Not at hx
  simp only [current_plain hx,past_plain hx]
  cases x with
  | ctrl i => exact (hx i rfl).elim
  | slot u z j => exact slot_row _ _ _ _ _ _ _
  | pool u => simp only [pool_late,mul_zero,sum_const_zero,add_zero,Screen.row,Calendar.seen,
                Memory.centered,readTest,above];rfl
  | spare =>
    unfold Board.apparatus
    simp only [spare_late h.legal h.balanced,mul_zero,sum_const_zero,add_zero]
    simp [Screen.row,Calendar.seen,Memory.centered,readTest,above];ring

end Signal
end Competing
