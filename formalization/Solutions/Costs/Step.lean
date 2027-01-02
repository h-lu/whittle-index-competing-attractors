module
public import Solutions.Costs.Factorial

/-! From the cost of one table to the full count transition. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Real
open scoped Classical
namespace Competing
variable {d : ℕ} {m l n : Counts d} {b : Budget} {D : Arm d}

def drawTables (m l n : Counts d) : Finset (CountTable d) :=
  (univ.filter (fun w : Draws m l => destinations w = n)).image drawTable

theorem drawTables.valid {t : CountTable d} (ht : t ∈ drawTables m l n) :
    NatTable (groups m l) n t := by
  obtain ⟨w,hw,rfl⟩ := mem_image.mp ht
  rw [← (mem_filter.mp hw).2]
  exact drawTable.valid w

theorem drawTables.card (h : Feasible b m l) (n : Counts d) :
    ((drawTables m l n).card:ℝ) ≤ exp (cells d * log (b.N+1:ℝ)) := by
  let f := fun t : CountTable d => fun i j => (⟨t i j % (b.N+1),
    Nat.mod_lt _ (Nat.succ_pos _)⟩ : Fin (b.N+1))
  have hv (t) (ht : t ∈ drawTables m l n) (i j) : (f t i j).val = t i j := by
    have h₁ : groups m l i ≤ b.N := (single_le_sum (f := groups m l)
      (fun _ _ => Nat.zero_le _) (mem_univ i)).trans_eq (groups_total h)
    exact Nat.mod_eq_of_lt (Nat.lt_succ_of_le (((valid ht).bound i j).trans h₁))
  have hi : Set.InjOn f ↑(drawTables m l n) := by
    intro t ht u hu he
    funext i j
    rw [← hv t ht,← hv u hu,he]
  have hk := card_le_card_of_injOn (t := univ) f (fun _ _ => mem_univ _) hi
  simp only [card_univ,Fintype.card_fun,Fintype.card_fin,State,CellRow,Fintype.card_prod,
    Fintype.card_bool,← pow_mul] at hk
  have ha : ((drawTables m l n).card:ℝ) ≤ (b.N+1:ℝ)^(d*(d*2)) := by exact_mod_cast hk
  refine ha.trans ?_
  rw [← exp_log (by positivity : 0 < (b.N+1:ℝ)),← exp_nat_mul,log_exp,exp_le_exp]
  apply mul_le_mul_of_nonneg_right _ (log_nonneg (by linarith [b.one_le]))
  unfold cells
  push_cast
  nlinarith [Nat.cast_nonneg (α := ℝ) d]

namespace Arm

theorem countStep_sum (D : Arm d) (m l n : Counts d) :
    D.countStep m l n = ∑ t ∈ drawTables m l n, D.tabProb m l t := by
  rw [countStep,← sum_filter]
  let s := univ.filter (fun w : Draws m l => destinations w = n)
  have h (w) (hw : w ∈ s) : drawTable w ∈ drawTables m l n := mem_image_of_mem _ hw
  rw [← sum_fiberwise_of_maps_to h]
  refine sum_congr rfl fun t ht => ?_
  rw [tabProb,← sum_filter]
  apply sum_congr _ (fun _ _ => rfl)
  ext w
  simp only [s,mem_filter,mem_univ,true_and]
  exact and_iff_right_of_imp (drawTable.dest (drawTables.valid ht))

theorem count_lower (hD : D.Stochastic) (hP : D.positive) (hm : ValidCounts b m)
    (hn : ValidCounts b n) :
    exp (-(b.N:ℝ)*D.oneCost b.alpha (proportions b m) (proportions b n) -
        (3*cells d + D.roundMod) * log (b.N+1:ℝ)) ≤ D.countStep m (wCounts b m) n := by
  obtain ⟨t,ht,he⟩ := rounded_table hD hP hm hn
  apply le_trans _ (tabProb_le hD ht)
  apply (le_log_iff_exp_le (tabProb_pos hP ht)).mp
  have hl := (abs_le.mp (tabProb_error hP hm ht)).1
  have hh := mul_le_mul_of_nonneg_left he b.N_real.le
  rw [mul_add,mul_div_cancel₀ _ b.N_real.ne'] at hh
  linarith

theorem count_upper (hP : D.positive) (hm : ValidCounts b m) (hn : ValidCounts b n) :
    D.countStep m (wCounts b m) n ≤
      exp (-(b.N:ℝ)*D.oneCost b.alpha (proportions b m) (proportions b n) +
        4*cells d * log (b.N+1:ℝ)) := by
  let v := -(b.N:ℝ)*D.oneCost b.alpha (proportions b m) (proportions b n) +
    3*cells d * log (b.N+1:ℝ)
  have h (t) (ht : t ∈ drawTables m (wCounts b m) n) :
      D.tabProb m (wCounts b m) t ≤ exp v := by
    have hh := drawTables.valid ht
    apply (log_le_iff_le_exp (tabProb_pos hP hh)).mp
    have hl := (abs_le.mp (tabProb_error hP hm hh)).2
    have hu := table_upper hP hm.simplex hn.simplex (hh.feasible hm)
    unfold v
    linarith [mul_le_mul_of_nonneg_left hu b.N_real.le]
  rw [countStep_sum]
  refine (sum_le_card_nsmul _ _ _ h).trans ?_
  rw [nsmul_eq_mul]
  apply (mul_le_mul_of_nonneg_right (drawTables.card hm.wip_feasible n) (exp_pos v).le).trans
  rw [← exp_add]
  unfold v
  exact le_of_eq (congrArg exp (by ring))

def stepConstant (D : Arm d) := 1 + D.stepMod + 4*cells d + D.roundMod

theorem stepConstant_pos (hP : D.positive) : 0 < D.stepConstant := by
  unfold stepConstant
  linarith [stepMod_nonneg hP,cells_nonneg d,roundMod_nonneg hP]

theorem count_estimate (hD : D.Stochastic) (hP : D.positive) (hm : ValidCounts b m)
    (hn : ValidCounts b n) :
    0 < D.countStep m (wCounts b m) n ∧
    |-(log (D.countStep m (wCounts b m) n))/b.N -
       D.oneCost b.alpha (proportions b m) (proportions b n)| ≤
      D.stepConstant * log (b.N+1:ℝ) / b.N := by
  have hl := count_lower hD hP hm hn
  have hp := (exp_pos _).trans_le hl
  have ht := (log_le_iff_le_exp hp).mpr (count_upper hP hm hn)
  have hb := (le_log_iff_exp_le hp).mpr hl
  have hg : 0 ≤ log (b.N+1:ℝ) := log_nonneg (by linarith [b.one_le])
  refine ⟨hp,?_⟩
  rw [div_sub' b.N_real.ne',abs_div,abs_of_pos b.N_real]
  apply div_le_div_of_nonneg_right _ b.N_real.le
  apply abs_le.mpr
  have h₁ : 4*cells d ≤ D.stepConstant := by
    unfold stepConstant; linarith [stepMod_nonneg hP,roundMod_nonneg hP]
  have h₂ : 3*cells d + D.roundMod ≤ D.stepConstant := by
    unfold stepConstant; linarith [stepMod_nonneg hP,cells_nonneg d]
  constructor <;> linarith [mul_le_mul_of_nonneg_right h₁ hg,mul_le_mul_of_nonneg_right h₂ hg]

end Arm
end Competing
