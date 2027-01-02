module
public import Solutions.Finite

/-! Verification of a one-arm gain certificate against arbitrary
history-dependent randomized policies in the frozen recursion. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Filter Topology
open scoped Classical
namespace Competing.Arm
variable {d : ℕ} {D : Arm d} {ν : ℝ}

theorem singleBound (hD : D.Stochastic) (σ : SinglePolicy d) (s c : ℝ) (v : State d → ℝ)
    (hv : ∀ h i, ∀ a ∈ (σ h i).support, s * (D.r a i - ν * bit a) +
      (∑ j, D.P a i j * v j) ≤ c + v i) (n : ℕ) (h : SinglePast d) (i : State d) :
    s * D.singleSum ν σ n h i ≤ n*c + v i + ‖v‖ := by
  induction n generalizing h i with
  | zero =>
    have hb : |v i| ≤ ‖v‖ := by simpa using norm_le_pi_norm v i
    rw [singleSum,mul_zero,Nat.cast_zero,zero_mul,zero_add]
    linarith [(abs_le.mp hb).1]
  | succ n ih =>
    rw [singleSum,mul_sum]
    simp_rw [mul_left_comm s (ENNReal.toReal _)]
    refine pmf_le _ fun a ha => ?_
    have ht := sum_le_sum (s := univ) fun j _ =>
      mul_le_mul_of_nonneg_left (ih ((i,a)::h) j) (hD.nonneg a i j)
    simp only [mul_add,sum_add_distrib,← sum_mul,hD.total,one_mul] at ht
    rw [Nat.cast_succ,mul_add,mul_sum]
    simp_rw [mul_left_comm s (D.P _ _ _)]
    linarith [hv h i a ha]

theorem singleUpper (hD : D.Stochastic) (σ : SinglePolicy d) (ι : PMF (State d))
    (s c : ℝ) (v : State d → ℝ)
    (hv : ∀ h i, ∀ a ∈ (σ h i).support, s * (D.r a i - ν * bit a) +
      (∑ j, D.P a i j * v j) ≤ c + v i) :
    ∃ b : ℕ → ℝ, Tendsto b atTop (𝓝 c) ∧
      ∀ᶠ n in atTop, s * D.singleAverage ν σ ι n ≤ b n := by
  let C := ‖v‖ + ‖v‖
  refine ⟨fun n => c + C / (n:ℝ),?_,?_⟩
  · simpa using (tendsto_natCast_atTop_atTop.const_div_atTop C).const_add c
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  rw [singleAverage,mul_div_assoc',div_le_iff₀ hn',add_mul,div_mul_cancel₀ _ hn'.ne']
  have h : s * ∑ i, (ι i).toReal * D.singleSum ν σ n [] i ≤ n*c+C := by
    rw [mul_sum]
    simp_rw [mul_left_comm s (ENNReal.toReal _)]
    refine pmf_le _ fun i _ => (singleBound hD σ s c v hv n [] i).trans ?_
    have hb : |v i| ≤ ‖v‖ := by simpa using norm_le_pi_norm v i
    unfold C
    linarith [(abs_le.mp hb).2]
  linarith

theorem single_limsup_le (hD : D.Stochastic) (σ : SinglePolicy d) (ι : PMF (State d))
    (c : ℝ) (v : State d → ℝ)
    (hv : ∀ i a, (D.r a i - ν * bit a) + (∑ j, D.P a i j * v j) ≤ c + v i) :
    limsup (D.singleAverage ν σ ι) atTop ≤ c := by
  obtain ⟨u,hu,h⟩ := singleUpper (ν := ν) hD σ ι 1 c v (fun _ i a _ => by simpa using hv i a)
  have : Nonempty (State d) := ⟨⟨0,hD.1⟩⟩
  obtain ⟨p,_,hm⟩ := exists_max_image univ
    (fun p : State d × Bool => -(D.r p.2 p.1 - ν * bit p.2)) univ_nonempty
  obtain ⟨l,hl,hl'⟩ := singleUpper (ν := ν) hD σ ι (-1)
    (-(D.r p.2 p.1 - ν * bit p.2)) (fun _ => 0)
    (fun _ i a _ => by simpa using hm (i,a) (mem_univ _))
  simp only [one_mul] at h
  have hb' : IsBoundedUnder (· ≥ ·) atTop (D.singleAverage ν σ ι) := by
    obtain ⟨b,hb⟩ := hl.isBoundedUnder_le
    refine isBoundedUnder_of_eventually_ge (a := -b) ?_
    filter_upwards [hl',hb] with n hn hn'
    change l n ≤ b at hn'
    linarith
  exact (limsup_le_limsup h hb'.isCoboundedUnder_le hu.isBoundedUnder_le).trans_eq hu.limsup_eq

theorem single_optimum (hD : D.Stochastic) (f : Rule d) (c : ℝ) (v : State d → ℝ)
    (he : ∀ i, c + v i = D.r (f i) i - ν * bit (f i) + ∑ j, D.P (f i) i j * v j)
    (hv : ∀ i a, D.r a i - ν * bit a + (∑ j, D.P a i j * v j) ≤ c + v i)
    (ι : PMF (State d)) :
    D.singleOpt ν ι = c ∧
    Tendsto (D.singleAverage ν (fun _ i => PMF.pure (f i)) ι) atTop (𝓝 c) := by
  let σ : SinglePolicy d := fun _ i => PMF.pure (f i)
  obtain ⟨u,hu,h⟩ := singleUpper (ν := ν) hD σ ι 1 c v (fun _ i a _ => by simpa using hv i a)
  have hs (h i) (a) (ha : a ∈ (σ h i).support) :
      -1 * (D.r a i - ν * bit a) + (∑ j, D.P a i j * -v j) ≤ -c + -v i := by
    have h' : a = f i := by simpa [σ] using ha
    subst a
    simp only [mul_neg,sum_neg_distrib]
    linarith [he i]
  obtain ⟨l,hl,hl'⟩ := singleUpper hD σ ι (-1) (-c) (fun j => -v j) hs
  have ht : Tendsto (D.singleAverage ν σ ι) atTop (𝓝 c) := by
    have hl'' := hl.neg
    rw [neg_neg] at hl''
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl'' hu ?_ ?_
    · filter_upwards [hl'] with n hn
      simp only [neg_one_mul] at hn
      exact neg_le.mp hn
    · simpa using h
  refine ⟨IsGreatest.csSup_eq ⟨⟨σ,ht.limsup_eq⟩,?_⟩,ht⟩
  rintro _ ⟨π,rfl⟩
  exact single_limsup_le hD π ι c v hv

end Competing.Arm
