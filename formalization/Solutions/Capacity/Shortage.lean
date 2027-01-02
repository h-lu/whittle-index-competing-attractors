module
public import Solutions.Capacity.Ratios

/-! The factor of N separates total shortfall from mean shortfall per
arm. The comparison only uses finite sums. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter Topology Real Finset
open scoped Classical
namespace Competing
namespace Capacity
variable {a c : ℝ} {K : ℕ} {f : ℕ → ℝ}

def total (K : ℕ) (f : ℕ → ℝ) := ∑ j ∈ range K, ((K-j:ℕ):ℝ)*f j

theorem total_lower (hK : 0 < K) (hf : ∀ j < K, 0 ≤ f j) :
    f (K-1) ≤ total K f := by
  have hv : ((K-(K-1):ℕ):ℝ) = 1 := by rw [show K-(K-1) = 1 by omega];norm_num
  exact (by rw [hv,one_mul] : f (K-1) = ((K-(K-1):ℕ):ℝ)*f (K-1)).trans_le
    (single_le_sum (f := fun j => ((K-j:ℕ):ℝ)*f j)
      (fun j hj => mul_nonneg (by positivity) (hf j (mem_range.mp hj)))
      (mem_range.mpr (by omega)))

theorem total_upper (hc : 0 < c) (hc' : c ≤ 1)
    (hf : ∀ j ≤ K, 0 ≤ f j) (hu : ∀ j < K, f j ≤ (1-c)*f (j+1)) :
    c^2 * total K f ≤ f K := by
  let T := ∑ j ∈ range (K+1), f j
  have ht : c * T ≤ f K := by
    have h1 : ∑ j ∈ range K, f j ≤ (1-c)*(∑ j ∈ range K, f (j+1)) := by
      rw [mul_sum]
      exact sum_le_sum fun j hj => hu j (mem_range.mp hj)
    have h2 : T = (∑ j ∈ range K, f (j+1)) + f 0 := sum_range_succ' ..
    have h3 : T = (∑ j ∈ range K, f j) + f K := sum_range_succ ..
    linarith [mul_le_mul_of_nonneg_left (show ∑ j ∈ range K, f (j+1) ≤ T by
      linarith [hf 0 (Nat.zero_le _)]) (sub_nonneg.mpr hc')]
  let g := fun j => (((K-j:ℕ):ℝ)+1)*f j
  have h1 : total K f ≤ (1-c)*(∑ j ∈ range K, g (j+1)) := by
    rw [mul_sum]
    refine sum_le_sum fun j hj => ?_
    have hj' := mem_range.mp hj
    have he : ((K-j:ℕ):ℝ) = ((K-(j+1):ℕ):ℝ)+1 := by
      rw [← Nat.cast_one (R := ℝ),← Nat.cast_add,show K-(j+1)+1 = K-j by omega]
    rw [he]
    exact (mul_le_mul_of_nonneg_left (hu j hj') (by positivity :
      0 ≤ ((K-(j+1):ℕ):ℝ)+1)).trans_eq (mul_left_comm ..)
  have h2 : ∑ j ∈ range K, g (j+1) ≤ total K f + T := by
    have hg : 0 ≤ g 0 := mul_nonneg (by positivity) (hf _ (Nat.zero_le _))
    refine (le_add_of_nonneg_right hg).trans_eq ?_
    rw [← sum_range_succ',sum_range_succ]
    simp only [g,add_mul,one_mul,sum_add_distrib,T,Nat.sub_self,Nat.cast_zero,
      zero_mul,zero_add,sum_range_succ,total,add_assoc]
  have ht' : 0 ≤ T := sum_nonneg fun j hj => hf j (Nat.le_of_lt_succ (mem_range.mp hj))
  have hh : c*total K f ≤ T := by
    linarith [mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr hc'),mul_nonneg hc.le ht']
  linarith [mul_le_mul_of_nonneg_left hh hc.le]

end Capacity

namespace Construction
open Capacity
variable {d : ℕ} {C : Construction d} {c : ℝ}

theorem shortage_eq (C : Construction d) (b : Budget) :
    C.shortage b = total b.K (bin b.N C.a) / b.N := by
  rw [shortage,total]
  congr 1
  simp only [bin,← mul_assoc]
  symm
  refine sum_subset (range_mono b.lt.le.step) ?_
  intro j _ hj
  have he : b.K ≤ j := not_lt.mp (mt mem_range.mpr hj)
  simp [Nat.sub_eq_zero_of_le he]

theorem shortage_bounds (ha : C.a ∈ Set.Ioo (0:ℝ) 1) (b : Budget) (hc : 0 < c)
    (hx : c ≤ C.a - b.alpha) :
    b.alpha*(1-C.a)*bin b.N C.a b.K / b.N ≤ C.shortage b ∧
    C.shortage b ≤ bin b.N C.a b.K / b.N / c^2 := by
  rw [shortage_eq]
  have hp (j) (hj : j ≤ b.K) := (bin_pos ha (hj.trans b.lt.le)).le
  refine ⟨div_le_div_of_nonneg_right ((bin_lower ha b).trans
    (total_lower b.pos fun j hj => hp j hj.le)) b.N_real.le,?_⟩
  rw [le_div_iff₀ (by positivity : 0 < c^2),div_mul_eq_mul_div,mul_comm]
  exact div_le_div_of_nonneg_right (total_upper hc (by linarith [b.alpha_pos,ha.2])
    hp (fun _ => bin_upper ha hc.le hx)) b.N_real.le

end Construction
end Competing
