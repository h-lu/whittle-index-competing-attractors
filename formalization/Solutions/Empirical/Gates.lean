module
public import Solutions.Empirical.Track

/-! A passive responsive label forces the high prefix test even with empirical controller widths. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Function
open scoped Classical
namespace Competing

open Memory Memory.Node Colony
open Background
namespace Empirical
variable {m p N K t u : ℕ} {P : Plan m p}

variable {b : Budget} {η : ℝ}

open Calendar
variable {n a d T : ℕ} {κ : ℝ} {B : Board n} {ε : ℚ} {θ : Trim n}
  {x : Row (2*n) (memory n) b.N}
  {z : Film (2*n) (memory n) b.N}
local notation "A" => B.table.make ε θ
local notation "D" => (B.δ:ℝ)
local notation "β₀" => Hardware.β (B.apparatus ε θ) b.alpha
local notation "X" => actual A b x z
local notation "Vₜ" => v A b x z
local notation "Yₜ" => y A b x z

theorem weight_large (n) : ((2*n:ℕ):ℝ)+3 ≤ weight n := by
  have hv : (0:ℝ) ≤ ((2*n:ℕ):ℝ) := Nat.cast_nonneg _
  unfold weight sizeError factor
  nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (memory n)) (sq_nonneg (((2*n:ℕ):ℝ)+3))]

theorem passive {x : Row m p b.N} {i : Fin b.N} {j : Ctrl m} (h : P.Admissible)
    (hj : ref j = true) (hi : x i = ctrl j) (ha : take b.K x i = false) :
    tail (P.device.measured (point b x)) j < signal P b.K x := by
  have hv : 0 < usage b.alpha (point b x) j := by
    rw [count]
    refine div_pos (Nat.cast_pos.mpr (card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hi,?_⟩⟩)) b.N_real
    simp [ha,hj]
  rw [h.legal.amount _ (simplex x),parts,ite_eq_left hj,reading] at hv
  have hp := (pos_of_mul_pos_right hv h.legal.eps_real.le).trans_le (min_le_right ..)
  exact sub_pos.mp (by simpa using hp)

namespace Run
variable (h : Run B ε θ κ η b T z)
include h

theorem raised (ht : start n ≤ t) (hu : t ≤ T) {i : Fin b.N} {j : Fin n}
    (hi : X t i = ctrl (gate j)) (ha : take b.K (X t) i = false) :
    81/10 ≤ Yₜ t := by
  let U := (A).device
  let f := U.measured (point b (X t))
  have he : tail U.w (gate j) = B.start j := B.tail_gate j
  have hp := passive h.fit.legal (gate_ref j) hi ha
  change tail f (gate j) < Yₜ t at hp
  have hl : |tail f (gate j) - tail U.w (gate j)| ≤ D/1000 := by
    rw [tail,tail,← sum_sub_distrib]
    exact (sum_le h.fit.pos.le (width b _ h.fit.legal (h.precise ht hu))).trans
      ((mul_le_mul_of_nonneg_right (weight_large n) h.fit.pos.le).trans h.small)
  rw [he] at hl
  linarith [(abs_le.mp hl).1,h.height j,h.fit.built.valid.delta.2]

theorem sign (ht : start n + margin n (Calendar.count n) ≤ t) (hu : t ≤ T)
    (hv : 0 < Vₜ t) (k : Step n) {i : Fin b.N} {j : Pos n}
    (hi : X (back t k) i = ctrl j) (hj : ref j = true)
    (ha : take b.K (X (back t k)) i = false) :
    0 ≤ (A).line j k := by
  change 0 ≤ B.line j k
  rcases Calendar.block (show j ≤ d0 (2*n) from of_decide_eq_true hj) with
    rfl|⟨l,rfl⟩|⟨l,rfl⟩
  · rw [B.end_line]
  · rw [B.flat_line]
  rw [B.gate_line]
  have hh := back_bounds t k (by unfold margin at ht;omega)
  exact (h.track (x := x)).sign h.stable h.fit.built.safe ht hu hv
    (h.raised (by unfold margin at ht;omega) (by omega) hi ha) l
end Run

end Empirical
end Competing
