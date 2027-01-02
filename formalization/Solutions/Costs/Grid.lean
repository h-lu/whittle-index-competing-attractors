module
public import Solutions.Costs.Rounding

/-! Rounding error for entropy tables in the actual count problem. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Real
namespace Competing
open Entropy
variable {d : ℕ} {D : Arm d} {b : Budget} {m l n : Counts d}

abbrev CountTable (d : ℕ) := CellRow d → State d → ℕ

def frequencies (N : ℕ) (t : CountTable d) : Table d := fun i j => (t i j:ℝ)/N

def groups (m l : Counts d) (i : CellRow d) := groupSize m l i.1 i.2

theorem groups_total (h : Feasible b m l) : ∑ i, groups m l i = b.N := by
  rw [Fintype.sum_prod_type]
  simp only [groups,Fintype.sum_bool,groupSize,Bool.false_eq_true,↓reduceIte,
    Nat.add_sub_of_le (h.2.1 _)]
  exact h.1

theorem ValidCounts.groups_eq (h : ValidCounts b m) :
    masses b.alpha (proportions b m) = fun i => (groups m (wCounts b m) i:ℝ)/b.N := by
  unfold masses
  rw [h.fraction_eq]
  rfl

theorem NatTable.feasible (hm : ValidCounts b m) {t : CountTable d}
    (h : NatTable (groups m (wCounts b m)) n t) :
    Coupled (masses b.alpha (proportions b m)) (proportions b n).ofLp (frequencies b.N t) := by
  rw [hm.groups_eq]
  exact h.normalized _

theorem Budget.one_le (b : Budget) : (1:ℝ) ≤ b.N := by exact_mod_cast b.N_pos

namespace Arm

def roundCoeff (D : Arm d) := (d+1:ℝ) * (1+2*D.amp) + 2
def roundMod (D : Arm d) := cells d * D.roundCoeff

theorem roundCoeff_pos (hP : D.positive) : 0 < D.roundCoeff := by
  have := amp_nonneg hP
  unfold roundCoeff
  positivity

theorem roundMod_nonneg (hP : D.positive) : 0 ≤ D.roundMod :=
  mul_nonneg (cells_nonneg d) (roundCoeff_pos hP).le

theorem cell_round (hD : D.Stochastic) (hP : D.positive) {a a' N : ℝ}
    (ha : a ∈ Set.Icc (0:ℝ) 1) (ha' : a' ∈ Set.Icc (0:ℝ) 1)
    (hN : 1 ≤ N) (he : |a-a'| ≤ (d+1:ℝ)/N) (i : CellRow d) (j : State d) :
    |(s a - a * D.logP i j) - (s a' - a' * D.logP i j)| ≤ D.roundCoeff * log (N+1)/N := by
  have hp : 0 < N := one_pos.trans_le hN
  have hl := log_plus hN
  have hm := log_le_log hp (le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 1))
  have hu : |D.logP i j| ≤ 2*D.amp * log (N+1) := by
    exact (logP_le hD hP _ _).trans (by nlinarith [amp_nonneg hP])
  rw [sub_sub_sub_comm,← sub_mul]
  refine (abs_sub ..).trans (add_le_add (s_mesh ha ha' hp) le_rfl |>.trans ?_)
  rw [abs_mul]
  calc
    _ ≤ (d+1:ℝ)/N * log (N+1) + 2*log (N+1)/N + (d+1:ℝ)/N * (2*D.amp * log (N+1)) :=
      add_le_add (add_le_add (mul_le_mul he hm (log_nonneg hN) (by positivity))
        (div_le_div_of_nonneg_right (by linarith) hp.le))
        (mul_le_mul he hu (abs_nonneg _) (by positivity))
    _ = _ := by unfold roundCoeff; ring

theorem rounded_table (hD : D.Stochastic) (hP : D.positive)
    (hm : ValidCounts b m) (hn : ValidCounts b n) :
    ∃ t, NatTable (groups m (wCounts b m)) n t ∧
      D.tableCost (masses b.alpha (proportions b m)) (frequencies b.N t) ≤
        D.oneCost b.alpha (proportions b m) (proportions b n) + D.roundMod * log (b.N+1) / b.N := by
  obtain ⟨u,hu,he⟩ := optimal_table hP b.alpha hm.simplex hn.simplex
  have hc := hu
  rw [hm.groups_eq] at hc
  obtain ⟨t,ht,ht'⟩ := NatTable.round (c := n) b.N_pos hc
  have hw := ht.feasible hm
  refine ⟨t,ht,?_⟩
  have h : |D.tableCost (masses b.alpha (proportions b m)) u -
      D.tableCost (masses b.alpha (proportions b m)) (frequencies b.N t)| ≤
      cells d * (D.roundCoeff * log (b.N+1) / b.N) := by
    apply table_mod
    · exact fun i j => cell_round hD hP (hu.mem hm.simplex i j) (hw.mem hm.simplex i j)
        b.one_le (by simpa [frequencies,State] using ht' i j) i j
    · intro i
      rw [sub_self,abs_zero]
      exact div_nonneg (mul_nonneg (roundCoeff_pos hP).le
        (log_nonneg (by linarith [b.one_le]))) b.N_real.le
  rw [he,← mul_div_assoc,← mul_assoc,← roundMod] at h
  linarith [(abs_le.mp h).1]

end Arm
end Competing
