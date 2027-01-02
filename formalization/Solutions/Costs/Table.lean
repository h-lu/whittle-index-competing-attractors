module
public import Solutions.Costs.Rematch

/-! The entropy table identity with both margins prescribed.
The row law on a group of zero size is free and chosen stochastic. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Real
namespace Competing
open Support Entropy
variable {d : ℕ} {x y : V d} {q : ℝ} {D : Arm d}

abbrev CellRow (d : ℕ) := State d × Bool
abbrev Table (d : ℕ) := CellRow d → State d → ℝ

def masses (q : ℝ) (x : V d) : CellRow d → ℝ := fun i => z q x i.1 i.2

theorem masses_sum (hx : simplex x) (q : ℝ) : ∑ i, masses q x i = 1 := by
  rw [Fintype.sum_prod_type]
  exact priority_total hx q

theorem masses_mem (hx : simplex x) (q : ℝ) (i : CellRow d) :
    masses q x i ∈ Set.Icc (0:ℝ) 1 :=
  ⟨priority_pos hx _ _ _, (priority_le hx q i.1 i.2).trans (hx.coord_le _)⟩

def tableOf (r : CellRow d → ℝ) (v : Transport d) : Table d :=
  fun i j => r i * v i.1 i.2 j

theorem plans.table {v : Transport d} (hv : v ∈ plans q x y) (hx : simplex x) :
    Coupled (masses q x) y.ofLp (tableOf (masses q x) v) := by
  refine ⟨fun i j => mul_nonneg (masses_mem hx q i).1 ((hv.1 _ _).1 j),fun i => ?_,fun j => ?_⟩
  · unfold tableOf
    rw [← mul_sum,show ∑ j, v i.1 i.2 j = 1 from (hv.1 _ _).2,mul_one]
  · rw [Fintype.sum_prod_type,← hv.2]
    simp only [vsum_apply,PiLp.smul_apply,smul_eq_mul,tableOf,masses]

theorem Coupled.plans {t : Table d} (ht : Coupled (masses q x) y.ofLp t) (hy : simplex y) :
    ∃ v ∈ Competing.plans q x y, tableOf (masses q x) v = t := by
  let r := masses q x
  let g := fun i => if r i = 0 then y else vec (fun j => t i j / r i)
  have hg (i) : simplex (g i) := by
    by_cases hz : r i = 0
    · simpa [g,hz] using hy
    unfold g
    rw [ite_eq_right hz]
    refine ⟨fun j => div_nonneg (ht.pos _ _) (ht.rpos _),?_⟩
    simp only [mass,vec_apply,← sum_div,ht.row]
    exact div_self hz
  have he (i j) : r i * g i j = t i j := by
    by_cases hz : r i = 0
    · rw [hz,zero_mul]
      exact le_antisymm (ht.pos i j) ((ht.bound _ _).trans_eq hz)
    simp [g,hz,vec_apply,mul_div_cancel₀ _ hz]
  let v := fun i a => g (i,a)
  have ht' : tableOf r v = t := funext fun i => funext fun j => he i j
  refine ⟨v,⟨fun i a => hg (i,a),?_⟩,ht'⟩
  ext j
  rw [← ht.col j,← ht',Fintype.sum_prod_type]
  simp only [vsum_apply,PiLp.smul_apply,smul_eq_mul,tableOf,r,masses]

def Arm.logP (D : Arm d) (i : CellRow d) (j : State d) := log (D.row i.1 i.2 j)

def Arm.tableCost (D : Arm d) (r : CellRow d → ℝ) (t : Table d) :=
  ∑ i, ((∑ j, (s (t i j) - t i j * D.logP i j)) - s (r i))

theorem Arm.tableCost_eq (hP : D.positive) (r : CellRow d → ℝ)
    {v : Transport d} (hv : ∀ i a, simplex (v i a)) :
    D.tableCost r (tableOf r v) = ∑ i, ∑ a, r (i,a) * kl (v i a) (D.row i a) := by
  rw [tableCost,Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => sum_congr rfl fun a _ => ?_
  rw [kl_expand (hv _ _) (hP _ _)]
  simp only [tableOf,logP,s_mul,sum_sub_distrib,sum_add_distrib,← sum_mul,← mul_sum]
  rw [show ∑ j, v i a j = 1 from (hv i a).2]
  simp only [mul_assoc,← mul_sum,s]
  ring

theorem Arm.optimal_table (hP : D.positive) (q : ℝ) (hx : simplex x) (hy : simplex y) :
    ∃ t : Table d, Coupled (masses q x) y.ofLp t ∧ D.tableCost (masses q x) t = D.oneCost q x y := by
  obtain ⟨v,hv,he,ht⟩ := oneCost_attained hP q hx hy
  have hh : v ∈ plans q x y := ⟨hv,he⟩
  exact ⟨_,plans.table hh hx,(tableCost_eq hP _ hv).trans ht.symm⟩

theorem Arm.table_upper (hP : D.positive) (hx : simplex x) (hy : simplex y)
    {t : Table d} (ht : Coupled (masses q x) y.ofLp t) :
    D.oneCost q x y ≤ D.tableCost (masses q x) t := by
  obtain ⟨v,hv,rfl⟩ := ht.plans hy
  rw [tableCost_eq hP _ hv.1]
  exact oneCost_le hP hx hy hv

end Competing
