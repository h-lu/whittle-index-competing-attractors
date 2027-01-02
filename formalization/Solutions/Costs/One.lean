module
public import Solutions.Orbits
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-! Compact attainment for a single controlled transport step. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Real
open scoped Classical
namespace Competing
open Support
variable {d : ℕ} {x y : V d} {D : Arm d} {A : RationalArm d} {q : ℝ}

theorem simplex_closed (d : ℕ) : IsClosed {x : V d | simplex x} := by
  simp only [simplex,Set.ofPred_and,Set.ofPred_forall,mass]
  exact IsClosed.inter (isClosed_iInter fun _ => isClosed_le continuous_const (by fun_prop))
    (isClosed_eq (by fun_prop) continuous_const)

theorem simplex_compact (d : ℕ) : IsCompact {x : V d | simplex x} := by
  refine (isCompact_closedBall (0 : V d) 1).of_isClosed_subset (simplex_closed d) ?_
  exact fun x hx => Metric.mem_closedBall.mpr (by simpa using simplex.norm_le hx)

theorem kl_expand (hx : simplex x) (hy : ∀ j, 0 < y j) :
    kl x y = ∑ j, (x j * log (x j) - x j * log (y j)) := by
  refine sum_congr rfl fun j _ => ?_
  rcases (hx.1 j).eq_or_lt with h|h
  · simp [← h]
  · rw [ite_eq_left h, log_div h.ne' (hy j).ne',mul_sub]

theorem kl_nonneg (hx : simplex x) (hy : simplex y) (hp : ∀ j, 0 < y j) : 0 ≤ kl x y := by
  have h (j) : x j - y j ≤ if 0 < x j then x j * log (x j / y j) else 0 := by
    rcases (hx.1 j).eq_or_lt with h|h
    · simp [← h,(hp j).le]
    · rw [ite_eq_left h]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left
        (one_sub_inv_le_log_of_pos (div_pos h (hp j))) h.le)
      rw [inv_div,mul_sub,mul_one,mul_div_cancel₀ _ h.ne']
  have hl := sum_le_sum (s := univ) fun j _ => h j
  rw [sum_sub_distrib,show ∑ j, x j = 1 from hx.2,show ∑ j, y j = 1 from hy.2,sub_self] at hl
  exact hl

@[simp] theorem kl_self (x : V d) : kl x x = 0 := by
  refine sum_eq_zero fun j _ => ?_
  split
  · rename_i h
    simp [div_self h.ne']
  · rfl

def Arm.positive (D : Arm d) : Prop := ∀ i a j, 0 < D.row i a j
theorem RationalArm.good.pos (h : A.good) : A.real.positive := by
  intro i a j
  change 0 < (A.transition a i j : ℝ)
  exact_mod_cast h.2.1 a i j

abbrev Transport (d : ℕ) := State d → Bool → V d

def plans (q : ℝ) (x y : V d) : Set (Transport d) :=
  {v | (∀ i a, simplex (v i a)) ∧ (∑ i, ∑ a, z q x i a • v i a) = y}

theorem plans_compact (q : ℝ) (x y : V d) : IsCompact (plans q x y) := by
  have hc : IsCompact {v : Transport d | ∀ i a, simplex (v i a)} :=
    isCompact_pi_infinite (s := fun _ : State d => {v : Bool → V d | ∀ a, simplex (v a)})
      (fun _ => isCompact_pi_infinite (s := fun _ => {p | simplex p}) (fun _ => simplex_compact d))
  rw [plans,Set.ofPred_and]
  exact hc.inter_right (isClosed_eq (by fun_prop) continuous_const)

theorem plans_nonempty (q : ℝ) (hx : simplex x) (hy : simplex y) : (plans q x y).Nonempty := by
  refine ⟨fun _ _ => y,fun _ _ => hy,?_⟩
  simp only [← sum_smul,priority_total hx,one_smul]

def Arm.expandedCost (D : Arm d) (q : ℝ) (x : V d) (v : Transport d) :=
  ∑ i, ∑ a, z q x i a * ∑ j, (v i a j * log (v i a j) - v i a j * log (D.row i a j))

theorem Arm.cost_eq {v : Transport d} (hP : D.positive) (hv : ∀ i a, simplex (v i a)) :
    D.expandedCost q x v = ∑ i, ∑ a, z q x i a * kl (v i a) (D.row i a) := by
  simp only [expandedCost,kl_expand (hv _ _) (hP _ _)]

theorem Arm.oneCost_set (hP : D.positive) (q : ℝ) (x y : V d) :
    D.oneCost q x y = sInf (D.expandedCost q x '' plans q x y) := by
  unfold oneCost
  congr 1
  ext c
  constructor
  · rintro ⟨v,hv,h,rfl⟩
    exact ⟨v,⟨hv,h⟩,cost_eq hP hv⟩
  · rintro ⟨v,⟨hv,h⟩,rfl⟩
    exact ⟨v,hv,h,cost_eq hP hv⟩

theorem Arm.cost_min (D : Arm d) (q : ℝ) (hx : simplex x) (hy : simplex y) :
    ∃ v ∈ plans q x y, IsLeast (D.expandedCost q x '' plans q x y) (D.expandedCost q x v) := by
  have hc : Continuous (D.expandedCost q x) := by
    unfold expandedCost
    fun_prop (disch := aesop)
  obtain ⟨v,hv,h⟩ := (plans_compact q x y).exists_isMinOn
    (plans_nonempty q hx hy) hc.continuousOn
  refine ⟨v,hv,Set.mem_image_of_mem _ hv,?_⟩
  rintro _ ⟨_,hw,rfl⟩
  exact h hw

theorem Arm.oneCost_attained (hP : D.positive) (q : ℝ) (hx : simplex x) (hy : simplex y) :
    ∃ v : Transport d, (∀ i a, simplex (v i a)) ∧ (∑ i, ∑ a, z q x i a • v i a) = y ∧
      D.oneCost q x y = ∑ i, ∑ a, z q x i a * kl (v i a) (D.row i a) := by
  obtain ⟨v,hv,h⟩ := cost_min D q hx hy
  exact ⟨v,hv.1,hv.2,(oneCost_set hP q x y).trans (h.csInf_eq.trans (cost_eq hP hv.1))⟩

theorem Arm.oneCost_le (hP : D.positive) (hx : simplex x) (hy : simplex y)
    {v : Transport d} (hv : v ∈ plans q x y) :
    D.oneCost q x y ≤ ∑ i, ∑ a, z q x i a * kl (v i a) (D.row i a) := by
  obtain ⟨w,_,h⟩ := cost_min D q hx hy
  rw [oneCost_set hP,h.csInf_eq,← cost_eq hP hv.1]
  exact h.2 (Set.mem_image_of_mem _ hv)

theorem Arm.oneCost_nonneg (hD : D.Stochastic) (hP : D.positive) (q : ℝ)
    (hx : simplex x) (hy : simplex y) : 0 ≤ D.oneCost q x y := by
  obtain ⟨v,hv,_,he⟩ := oneCost_attained hP q hx hy
  rw [he]
  exact sum_nonneg fun i _ => sum_nonneg fun a _ =>
    mul_nonneg (priority_pos hx ..) (kl_nonneg (hv i a) (hD.2 i a) (hP i a))

theorem Arm.oneCost_fluid (hD : D.Stochastic) (hP : D.positive) (q : ℝ) (hx : simplex x) :
    D.oneCost q x (D.fluid q x) = 0 := by
  have hy := fluid_simplex hD q hx
  have hv : D.row ∈ plans q x (D.fluid q x) := by
    refine ⟨hD.2,?_⟩
    ext j
    simp only [fluid_apply,vsum_apply,PiLp.smul_apply,smul_eq_mul,row_apply]
  exact le_antisymm (by simpa using oneCost_le hP hx hy hv) (oneCost_nonneg hD hP q hx hy)

end Competing
