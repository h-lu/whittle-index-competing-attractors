module
public import Solutions.Costs.Table

/-! Uniform constants depending only on the size and reciprocals of
the strictly positive transition probabilities. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Real
namespace Competing
open Support Entropy
variable {d : ℕ} {D : Arm d} {x y x' y' : V d} {q q' : ℝ}

def Arm.amp (D : Arm d) : ℝ := ∑ i, ∑ a, ∑ j, 1 / D.P a i j

theorem Arm.amp_nonneg (hP : D.positive) : 0 ≤ D.amp :=
  sum_nonneg fun i _ => sum_nonneg fun a _ => sum_nonneg fun j _ => (one_div_pos.mpr (hP i a j)).le

theorem Arm.logP_le (hD : D.Stochastic) (hP : D.positive) (i : CellRow d) (j : State d) :
    |D.logP i j| ≤ D.amp := by
  let r := D.row i.1 i.2 j
  have hr : 0 < r := hP ..
  have hm : r ≤ 1 := (hD.2 i.1 i.2).coord_le _
  have ht : |log r| ≤ 1/r := by
    rw [abs_of_nonpos (log_nonpos hr.le hm),one_div]
    linarith [one_sub_inv_le_log_of_pos hr]
  exact ht.trans ((single_le_sum (f := fun j => 1/D.P i.2 i.1 j)
      (fun k _ => (one_div_pos.mpr (hP i.1 i.2 k)).le) (mem_univ j)).trans
    ((single_le_sum (f := fun a => ∑ j, 1/D.P a i.1 j)
      (fun a _ => sum_nonneg fun k _ => (one_div_pos.mpr (hP i.1 a k)).le) (mem_univ i.2)).trans
    (single_le_sum (f := fun b => ∑ a, ∑ j, 1/D.P a b j)
      (fun b _ => sum_nonneg fun a _ => sum_nonneg fun k _ => (one_div_pos.mpr (hP b a k)).le)
      (mem_univ i.1))))

def cells (d : ℕ) : ℝ := d * 2 * (d+1 : ℝ)

theorem cells_nonneg (d : ℕ) : 0 ≤ cells d := by unfold cells; positivity

theorem sum_mod {I : Type*} [Fintype I] {f g : I → ℝ} {c : ℝ}
    (h : ∀ i, |f i - g i| ≤ c) : |∑ i, f i - ∑ i, g i| ≤ Fintype.card I * c := by
  rw [← sum_sub_distrib]
  exact (abs_sum_le_sum_abs ..).trans ((sum_le_sum fun i _ => h i).trans_eq (by simp))

theorem Arm.table_mod {t u : Table d} {r r' : CellRow d → ℝ} {C : ℝ}
    (ht : ∀ i j, |(s (t i j) - t i j * D.logP i j) - (s (u i j) - u i j * D.logP i j)| ≤ C)
    (hr : ∀ i, |s (r i) - s (r' i)| ≤ C) :
    |D.tableCost r t - D.tableCost r' u| ≤ cells d * C := by
  have he : cells d * C = Fintype.card (CellRow d) * (Fintype.card (State d) * C + C) := by
    simp [cells,CellRow,State]
    ring
  rw [he]
  apply sum_mod
  intro i
  rw [sub_sub_sub_comm]
  exact (abs_sub ..).trans (add_le_add (sum_mod (ht i)) (hr i))

theorem norm_change {a b : ℝ} (ha : a ∈ Set.Icc (0:ℝ) 1) (hb : b ∈ Set.Icc (0:ℝ) 1) :
    |a-b| ≤ √|a-b| := by
  have h : |a-b| ≤ 1 := abs_le.mpr (by constructor <;> linarith [ha.1,ha.2,hb.1,hb.2])
  exact le_sqrt_of_sq_le (by nlinarith [abs_nonneg (a-b)])

theorem Arm.cell_mod (hD : D.Stochastic) (hP : D.positive) {a b M : ℝ}
    (ha : a ∈ Set.Icc (0:ℝ) 1) (hb : b ∈ Set.Icc (0:ℝ) 1) (h : |a-b| ≤ M)
    (i : CellRow d) (j : State d) :
    |(s a - a * D.logP i j) - (s b - b * D.logP i j)| ≤ (2 + D.amp) * √M := by
  rw [sub_sub_sub_comm,← sub_mul,add_mul]
  refine (abs_sub ..).trans (add_le_add ((s_sqrt ha hb).trans ?_) ?_)
  · exact mul_le_mul_of_nonneg_left (sqrt_le_sqrt h) (by norm_num)
  · rw [abs_mul,mul_comm]
    exact mul_le_mul (logP_le hD hP i j) ((norm_change ha hb).trans (sqrt_le_sqrt h))
      (abs_nonneg _) (amp_nonneg hP)

theorem Coupled.mem {t : Table d} (h : Coupled (masses q x) y.ofLp t)
    (hx : simplex x) (i j) : t i j ∈ Set.Icc (0:ℝ) 1 :=
  ⟨h.pos _ _,(h.bound i j).trans (masses_mem hx _ _).2⟩

theorem Arm.table_sqrt (hD : D.Stochastic) (hP : D.positive)
    (hx : simplex x) (hx' : simplex x') {t u : Table d} {M : ℝ}
    (ht : Coupled (masses q x) y.ofLp t) (hu : Coupled (masses q' x') y'.ofLp u)
    (he : ∀ i j, |t i j - u i j| ≤ M) (hr : ∀ i, |masses q x i - masses q' x' i| ≤ M) :
    |D.tableCost (masses q x) t - D.tableCost (masses q' x') u| ≤
      cells d * ((2+D.amp) * √M) := by
  apply table_mod (fun i j => cell_mod hD hP (ht.mem hx i j) (hu.mem hx' i j) (he i j) i j)
  intro i
  refine (s_sqrt (masses_mem hx _ _) (masses_mem hx' _ _)).trans ?_
  exact mul_le_mul (le_add_of_nonneg_right (amp_nonneg hP)) (sqrt_le_sqrt (hr i))
    (sqrt_nonneg _) (by linarith [amp_nonneg hP])

def changeSize (q q' : ℝ) (x y x' y' : V d) := |q-q'| + tv x x' + tv y y'
def sensitivity (d : ℕ) : ℝ := 2 * (d+2:ℝ)
def Arm.stepMod (D : Arm d) : ℝ := cells d * (2+D.amp) * sensitivity d

theorem change_nonneg (q q' : ℝ) (x y x' y' : V d) : 0 ≤ changeSize q q' x y x' y' :=
  add_nonneg (add_nonneg (abs_nonneg _) (tv_nonneg ..)) (tv_nonneg ..)

theorem mass_diff (q q' : ℝ) (x x' : V d) (i : CellRow d) :
    |masses q x i - masses q' x' i| ≤ sensitivity d * (|q-q'| + tv x x') := by
  refine (priority_diff q q' x x' _ _).trans ?_
  unfold sensitivity
  rw [mul_comm 2, mul_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith [tv_norm x x',abs_nonneg (q-q')]) (by positivity)

theorem Arm.stepMod_nonneg (hP : D.positive) : 0 ≤ D.stepMod := by
  have := amp_nonneg hP
  have := cells_nonneg d
  unfold stepMod sensitivity
  positivity

end Competing

namespace Competing.Arm
open Finset Real Support
variable {d : ℕ} {D : Arm d} {x y x' y' : V d} {q q' : ℝ}

theorem oneCost_change (hD : D.Stochastic) (hP : D.positive) (q q' : ℝ)
    (hx : simplex x) (hy : simplex y) (hx' : simplex x') (hy' : simplex y') :
    D.oneCost q' x' y' - D.oneCost q x y ≤ D.stepMod * √(changeSize q q' x y x' y') := by
  obtain ⟨t,ht,he⟩ := optimal_table hP q hx hy
  obtain ⟨u,hu,hb⟩ := ht.rematch (r' := masses q' x') (c' := y'.ofLp)
    (fun i => (masses_mem hx' _ _).1) hy'.1
    ((masses_sum hx' _).trans (masses_sum hx _).symm) (hy'.2.trans hy.2.symm)
  let a := changeSize q q' x y x' y'
  have ha : 0 ≤ a := change_nonneg ..
  have hs : 2 ≤ sensitivity d := by unfold sensitivity; linarith [Nat.cast_nonneg (α := ℝ) d]
  have ht' (i j) : |t i j - u i j| ≤ sensitivity d * a := by
    refine (hb i j).trans ?_
    unfold a changeSize
    rw [mul_add]
    exact add_le_add (mass_diff ..)
      ((tv_coord y y' j).trans (mul_le_mul_of_nonneg_right hs (tv_nonneg ..)))
  have hr (i) : |masses q x i - masses q' x' i| ≤ sensitivity d * a :=
    (mass_diff ..).trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (tv_nonneg ..))
      (by linarith))
  have hh := table_sqrt hD hP hx hx' ht hu ht' hr
  rw [he,abs_sub_comm] at hh
  refine (sub_le_sub (table_upper hP hx' hy' hu) (le_refl _)).trans
    ((le_abs_self _).trans (hh.trans ?_))
  rw [sqrt_mul (by linarith : 0 ≤ sensitivity d),← mul_assoc,← mul_assoc]
  unfold stepMod
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (sqrt_le_iff.mpr ⟨by linarith,by nlinarith⟩)
      (mul_nonneg (cells_nonneg _) (by linarith [amp_nonneg hP]))) (sqrt_nonneg _)

theorem oneCost_mod (hD : D.Stochastic) (hP : D.positive) (q q' : ℝ)
    (hx : simplex x) (hy : simplex y) (hx' : simplex x') (hy' : simplex y') :
    |D.oneCost q x y - D.oneCost q' x' y'| ≤ D.stepMod * √(changeSize q q' x y x' y') := by
  refine abs_sub_le_iff.mpr ⟨?_,oneCost_change hD hP q q' hx hy hx' hy'⟩
  simpa only [changeSize,abs_sub_comm q' q,tv_symm x' x,tv_symm y' y] using
    oneCost_change hD hP q' q hx' hy' hx hy

theorem oneCost_cap (hD : D.Stochastic) (hP : D.positive) (q : ℝ)
    (hx : simplex x) (hy : simplex y) : D.oneCost q x y ≤ D.amp := by
  have h (i a) : kl y (D.row i a) ≤ D.amp := by
    rw [kl_expand hy (hP i a)]
    calc
      _ ≤ ∑ j, y j * D.amp := by
        refine sum_le_sum fun j _ => ?_
        rw [← mul_sub]
        have ht : |log (D.row i a j)| ≤ D.amp := logP_le hD hP (i,a) j
        exact mul_le_mul_of_nonneg_left
          (by linarith [(abs_le.mp ht).1,log_nonpos (hy.1 j) (hy.coord_le j)]) (hy.1 _)
      _ = _ := by rw [← sum_mul,← mass,hy.2,one_mul]
  have hp : (fun _ _ => y) ∈ plans q x y :=
    ⟨fun _ _ => hy,by simp only [← sum_smul,priority_total hx,one_smul]⟩
  refine (oneCost_le hP hx hy hp).trans ?_
  refine (sum_le_sum fun i _ => sum_le_sum fun a _ =>
    mul_le_mul_of_nonneg_left (h i a) (priority_pos hx q i a)).trans_eq ?_
  simp only [← sum_mul,priority_total hx,one_mul]

end Competing.Arm
