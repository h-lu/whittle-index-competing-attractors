module
public import Solutions.Signal.Prefix
public import Solutions.Innovation.Maximal

/-! Exchange period prefixes with raw dates. A discrepancy in the deterministic transmitting sequence becomes a single deterministic weight at each innovation. -/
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

open Real Innovation
variable {L : ℕ}

theorem exchange (hl : 0 < L) (f g : ℕ → ℝ) (n : ℕ) :
    (∑ j ∈ range n, g j * ∑ i ∈ range ((j+1)*L), f i) =
    ∑ i ∈ range (n*L), (∑ j ∈ Ico (i/L) n, g j) * f i := by
  have he (j) (hj : j ∈ range n) :
      (∑ i ∈ range ((j+1)*L), f i) =
        ∑ i ∈ range (n*L), if i/L ≤ j then f i else 0 := by
    rw [← sum_filter]
    congr 1
    ext i
    simp only [mem_filter,mem_range,← Nat.lt_succ_iff,Nat.div_lt_iff_lt_mul hl]
    exact iff_and_self.mpr fun hi => hi.trans_le (Nat.mul_le_mul_right _ (mem_range.mp hj))
  rw [sum_congr rfl (fun j hj => congrArg (g j * ·) (he j hj))]
  simp only [mul_sum,mul_ite,mul_zero]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_filter,sum_mul]
  congr 1
  ext j
  simp [and_comm]

theorem triangle_eq (hl : 0 < L) (f : ℕ → ℝ) (n : ℕ) (r : ℝ) :
    (∑ i ∈ range (n*L), triangle r n L i * f i) =
      r / (n*√n) * (∑ j ∈ range n, ∑ i ∈ range ((j+1)*L), f i) := by
  have hh := exchange hl f (fun _ => 1) n
  simp only [one_mul,sum_const,nsmul_eq_mul,Nat.card_Ico,mul_one] at hh
  rw [hh,mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have hu := (Nat.div_lt_iff_lt_mul hl).mpr (mem_range.mp hi)
  rw [Nat.cast_sub hu.le,triangle,Innovation.factor]
  ring

def rawSum (G : Screen m) (P : Plan m p) (b : Budget) (x : ℕ → Row m p b.N)
    (a : Bool) (L l : ℕ) :=
  ∑ i ∈ range (l*L), scaled P b (view G P.device a (i+1)) (x i) (x (i+1))

theorem statistic_eq (G : Screen m) (P : Plan m p) (b : Budget) (x : ℕ → Row m p b.N)
    (r : ℝ) (n : ℕ) (hl : 0 < L) (j : Fin 2) :
    statistic G P b (triangle r n L) (n*L) x j =
      r / (n*√n) * ∑ k ∈ range n, rawSum G P b x (side j) L (k+1) := by
  simp only [statistic,vsum_apply,PiLp.smul_apply,smul_eq_mul]
  exact triangle_eq hl _ n r


open Calendar Mass
variable {B : Board n} {ε : ℚ} {θ : Trim n} {w : Bool → Fin n → ℚ} {a : Bool}
local notation "nn" => 2*n
local notation "L" => period n
local notation "H" => B.apparatus ε θ
local notation "Q" => B.table.make ε θ
local notation "D" => Node (2*n) (memory n)
local notation "Vn" => V (size (2*n) (memory n))

variable {e : ℕ → V (size (2*n) (memory n))} {l T : ℕ} {η : ℝ}

theorem raw_eq (X : ℕ → Row (2*n) (memory n) b.N) (l : ℕ) :
    rawSum (Calendar.seen w B) Q b X a L l =
      √b.N * running B ε θ w a (error Q b X) l := by
  rw [running,mul_sum]
  rfl

end Signal
end Competing
