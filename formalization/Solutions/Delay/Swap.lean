module
public import Solutions.Delay.Equation

/-! Adjacent transpositions in the numbered priority order. Only two
prefixes change, with an exact formula even for off-grid quotas. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset
open scoped Classical
namespace Competing
open Support
variable {d : ℕ} {i j l : State d} {q : ℝ} {x : V d}

theorem swap_else (h : j.val = i.val + 1) (hi : l ≠ i) (hj : l ≠ j) :
    ranked (swapRank i j) q x l = Arm.allocation q x l := by
  have he : univ.filter (fun k => swapRank i j k < swapRank i j l) = Iio l := by
    ext k
    simp only [mem_filter,mem_univ,true_and,mem_Iio,swapRank,
      Equiv.swap_apply_of_ne_of_ne hi hj]
    by_cases hk : k = i
    · rw [hk,Equiv.swap_apply_left,Fin.lt_def];simp only [Fin.ext_iff,ne_eq] at *;omega
    by_cases hk' : k = j
    · rw [hk',Equiv.swap_apply_right,Fin.lt_def];simp only [Fin.ext_iff,ne_eq] at *;omega
    rw [Equiv.swap_apply_of_ne_of_ne hk hk'];rfl
  rw [ranked,he]
  rfl

theorem swap_left (h : j.val = i.val + 1) :
    ranked (swapRank i j) q x i = Memory.clip (x i) (q - (before x i + x j)) := by
  have he : univ.filter (fun k => swapRank i j k < swapRank i j i) = insert j (Iio i) := by
    ext k
    simp only [mem_filter,mem_univ,true_and,mem_insert,mem_Iio,swapRank,Equiv.swap_apply_left]
    by_cases hk : k = i
    · rw [hk,Equiv.swap_apply_left];simp only [Fin.ext_iff,Fin.lt_def] at *;omega
    by_cases hk' : k = j
    · rw [hk',Equiv.swap_apply_right]; simp [Fin.lt_def,h]
    rw [Equiv.swap_apply_of_ne_of_ne hk hk',Fin.lt_def];simp only [Fin.ext_iff] at *;omega
  rw [ranked,he,sum_insert (by simp [(adjacent h).not_gt]),add_comm]
  rfl

theorem swap_right (h : j.val = i.val + 1) :
    ranked (swapRank i j) q x j = Memory.clip (x j) (q - before x i) := by
  have he : univ.filter (fun k => swapRank i j k < swapRank i j j) = Iio i := by
    ext k
    simp only [mem_filter,mem_univ,true_and,mem_Iio,swapRank,Equiv.swap_apply_right]
    by_cases hk : k = i
    · rw [hk,Equiv.swap_apply_left];simp only [Fin.ext_iff,Fin.lt_def] at *;omega
    by_cases hk' : k = j
    · rw [hk',Equiv.swap_apply_right];simp only [Fin.ext_iff,Fin.lt_def] at *;omega
    rw [Equiv.swap_apply_of_ne_of_ne hk hk'];rfl
  rw [ranked,he]
  rfl

namespace Arm
variable {D : Arm d}

theorem ranked_bounds (hx : simplex x) (r : State d → ℕ) (q : ℝ) (i) :
    0 ≤ ranked r q x i ∧ ranked r q x i ≤ x i :=
  ⟨le_min (hx.1 _) (le_max_right ..),min_le_left ..⟩

theorem ranked_test (D : Arm d) (r : State d → ℕ) (q : ℝ) (x : V d) (j) :
    D.rankedMean r q x j =
      ∑ i, ((x i-ranked r q x i)*D.P false i j + ranked r q x i*D.P true i j) := by
  simp only [rankedMean,vsum_apply,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,row_apply]

theorem ranked_min (hx : simplex x) (r : State d → ℕ) (q : ℝ) (j) {a : ℝ}
    (ha : ∀ i u, a ≤ D.P u i j) : a ≤ D.rankedMean r q x j := by
  rw [ranked_test]
  calc
    a = ∑ i, x i*a := by rw [← sum_mul,← mass,hx.2,one_mul]
    _ ≤ _ := sum_le_sum fun i _ => by
      obtain ⟨hb,hc⟩ := ranked_bounds hx r q i
      linarith [mul_le_mul_of_nonneg_left (ha i true) hb,
        mul_le_mul_of_nonneg_left (ha i false) (sub_nonneg.mpr hc)]

theorem ranked_valid (hD : D.Stochastic) (hx : simplex x) (r : State d → ℕ) (q : ℝ) :
    simplex (D.rankedMean r q x) := by
  refine ⟨fun j => ranked_min hx r q j fun i u => (hD.2 i u).1 j,?_⟩
  simp only [mass,ranked_test]
  rw [sum_comm]
  simp only [sum_add_distrib,← mul_sum,hD.total,mul_one,sub_add_cancel]
  exact hx.2

end Arm

namespace Memory.Hardware.Legal
open Node Mass
variable {m p : ℕ} {A : Hardware m p} (h : A.Legal)
include h

theorem low_row (v : QVec (size m p)) (i) (u) :
    2*(A.ε:ℝ) ≤ (A.arm v).real.P u i (low m p) := by
  have hr : 2*A.ε ≤ coeff A.reset first := by
    have hu := plus_coeff (uniform_prob m p).1 first
    have ht (k : Ctrl m) : flag (first : Node m p) (ctrl k) = 0 := by simp [flag,first]
    have hm : flag (first : Node m p) mate = 0 := by
      simp [flag,first,mate];intro he;simpa using congrFun he 0
    rw [coeff,reset_apply]
    simp only [ht,hm,mul_zero,sum_const_zero,show flag (first : Node m p) spare = 0 by
      simp [flag,first],show flag (first : Node m p) first = 1 by simp [flag]]
    change 0 ≤ uniform m p (flag first) at hu
    nlinarith [mul_nonneg h.eps.le hu]
  obtain ⟨y,rfl⟩ := num.surjective i
  change _ ≤ ((A.arm v).transition u (num y) (num first) : ℝ)
  rw [transition,← Rat.cast_ofNat (n := 2),← Rat.cast_mul,Rat.cast_le]
  exact hr.trans (le_add_of_nonneg_right (mul_nonneg h.survive.le
    (plus_coeff (h.go_prob u y).1 first)))

theorem stochastic (v : QVec (size m p)) : (A.arm v).real.Stochastic := by
  refine ⟨size_pos ..,fun i a => ⟨fun j => Rat.cast_nonneg.mpr (h.step_pos ..).le,?_⟩⟩
  change ∑ j, (Mass.coeff (A.step a (num.symm i)) (num.symm j) : ℝ) = 1
  rw [← Rat.cast_sum,Mass.reindex,h.step_total,Rat.cast_one]

end Memory.Hardware.Legal
end Competing
