module
public import Solutions.Recurrence.Frame
public import Solutions.Comparison.Rounding

/-! Rational simplex meshes. No information about recurrence enters the covering bound. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Filter Topology
namespace Competing
variable {d n : ℕ} {x : V d}

theorem simplex.round (hx : simplex x) (n : ℕ) :
    ∃ m : Counts d, ∑ i, m i = n ∧ ∀ i, |(m i : ℝ) - n*x i| ≤ 1 := by
  let lo := fun i => ⌊(n:ℝ)*x i⌋₊
  have hl (i) : (lo i : ℝ) ≤ n*x i := Nat.floor_le (mul_nonneg (by positivity) (hx.1 _))
  have hu (i) : n*x i ≤ (lo i : ℝ) + 1 := (Nat.lt_floor_add_one _).le
  have he : (∑ i, n*x i) = (n:ℝ) := by rw [← mul_sum,← mass,hx.2,mul_one]
  have hb : ∑ i, lo i ≤ n := by
    exact_mod_cast (sum_le_sum (s := univ) fun i _ => hl i).trans_eq he
  have hc : n ≤ ∑ i, (lo i + 1) := by
    exact_mod_cast he.symm.trans_le (sum_le_sum (s := univ) fun i _ => hu i)
  obtain ⟨m,hm,he'⟩ := Comparison.fill lo (fun i => lo i+1) (fun _ => Nat.le_succ _) n hb hc
  refine ⟨m,he',fun i => ?_⟩
  have ht : (lo i : ℝ) ≤ m i := by exact_mod_cast (hm i).1
  have hw : (m i : ℝ) ≤ (lo i : ℝ) + 1 := by exact_mod_cast (hm i).2
  exact abs_le.mpr (by constructor <;> linarith [hl i,hu i])

abbrev Grid (d n : ℕ) := State d → Fin (n+1)

def Grid.frac (m : Grid d n) : QVec d := fun i => ((m i).val:ℚ) / n

def Grid.pt (m : Grid d n) : V d := realVec (Grid.frac m)

@[simp] theorem Grid.pt_apply (m : Grid d n) (i : State d) :
    Grid.pt m i = ((m i).val:ℝ) / n := by simp [Grid.pt,realVec,vec_apply,Grid.frac]

theorem Grid.round (hx : simplex x) (hn : 0 < n) :
    ∃ m : Grid d n, (∑ i, (m i).val) = n ∧ simplex (Grid.pt m) ∧ tv (Grid.pt m) x ≤ d / (n:ℝ) := by
  obtain ⟨m,hm,ht⟩ := hx.round n
  let g := fun i => (⟨m i,Nat.lt_succ_of_le ((single_le_sum (f := m) (fun _ _ => Nat.zero_le _)
    (mem_univ i)).trans_eq hm)⟩ : Fin (n+1))
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hs : (∑ i, ((g i).val:ℝ)) = (n:ℝ) := by exact_mod_cast hm
  refine ⟨g,hm,⟨fun i => by rw [Grid.pt_apply]; positivity,?_⟩,?_⟩
  · simp only [mass,Grid.pt_apply,← sum_div,hs,div_self hn'.ne']
  · have hl (i) : |Grid.pt g i - x i| ≤ 1/(n:ℝ) := by
      rw [Grid.pt_apply,div_sub' hn'.ne',abs_div,abs_of_pos hn']
      exact div_le_div_of_nonneg_right (by simpa [mul_comm] using ht i) hn'.le
    have hb := sum_le_sum (s := univ) fun i _ => hl i
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one_div] at hb
    unfold tv
    linarith [show (0:ℝ) ≤ d/(n:ℝ) by positivity]

theorem simplex.grid (hx : simplex x) (b : Budget) :
    ∃ m, ValidCounts b m ∧ tv (proportions b m) x ≤ d / (b.N:ℝ) := by
  obtain ⟨m,hm,_,ht⟩ := Grid.round hx b.N_pos
  refine ⟨fun i => (m i).val,hm,?_⟩
  rwa [show proportions b (fun i => (m i).val) = Grid.pt m by ext; simp [proportions,vec_apply]]

end Competing
