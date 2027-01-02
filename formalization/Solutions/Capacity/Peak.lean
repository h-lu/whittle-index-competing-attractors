module
public import Solutions.Capacity.Shortage
public import Mathlib.Analysis.SpecialFunctions.Stirling

/-! Factor the mass at K into the capacity exponential and an exact
Stirling correction. No asymptotic equivalence is substituted for the
binomial shortfall. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter Topology Real Finset Stirling
open scoped Classical
namespace Competing.Capacity
variable {d : ℕ} {C : Construction d} {n : ℕ}

def W (n : ℕ) := stirlingSeq n * √2
def lowW := √π * √2
def highW := exp 1

theorem low_pos : 0 < lowW := by unfold lowW; positivity
theorem high_pos : 0 < highW := by unfold highW; positivity

theorem W_bounds (hn : 0 < n) : W n ∈ Set.Icc lowW highW := by
  refine ⟨mul_le_mul_of_nonneg_right (sqrt_pi_le_stirlingSeq hn.ne') (by positivity),?_⟩
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have hh : stirlingSeq (m+1) ≤ stirlingSeq 1 := stirlingSeq'_antitone (Nat.zero_le m)
  exact (mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ √(2:ℝ))).trans_eq
    (by rw [stirlingSeq_one,div_mul_cancel₀ _ (by positivity)];rfl)

theorem factorial (hn : 0 < n) :
    (n.factorial:ℝ) = W n * √(n:ℝ) * ((n:ℝ)/exp 1)^n := by
  rw [W,stirlingSeq,sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
  field_simp

theorem factor (b : Budget) :
    bin b.N b.alpha b.K * (W b.K * √b.K * (W (b.N-b.K) * √(b.N-b.K:ℕ))) =
      W b.N * √b.N := by
  have ht := Nat.sub_pos_of_lt b.lt
  have hk := b.pos
  have hn := b.N_real
  have hv : (1-b.alpha) = ((b.N-b.K:ℕ):ℝ)/b.N := by rw [b.tail_eq,mul_div_cancel_right₀ _ hn.ne']
  have h1 := low_pos.trans_le (W_bounds hk).1
  have h2 := low_pos.trans_le (W_bounds ht).1
  rw [bin,Nat.cast_choose ℝ b.lt.le,factorial b.N_pos,factorial hk,factorial ht,hv]
  unfold Budget.alpha
  have he : ((b.N:ℝ)/exp 1)^b.N =
      ((b.N:ℝ)/exp 1)^b.K * ((b.N:ℝ)/exp 1)^(b.N-b.K) := by
    rw [← pow_add,Nat.add_sub_of_le b.lt.le]
  rw [he]
  simp only [div_pow]
  field_simp

theorem rate (ha : C.a ∈ Set.Ioo (0:ℝ) 1) (b : Budget) :
    b.decay (C.capRate b.alpha) = (C.a/b.alpha)^b.K *
      ((1-C.a)/(1-b.alpha))^(b.N-b.K) := by
  have h1 := ha.1
  have h2 := sub_pos.mpr ha.2
  have h3 := b.alpha_pos
  have h4 := sub_pos.mpr b.alpha_lt
  have h : -(b.N:ℝ)*C.capRate b.alpha =
      b.K * log (C.a/b.alpha) + ((b.N-b.K:ℕ):ℝ)*log ((1-C.a)/(1-b.alpha)) := by
    rw [Construction.capRate,b.K_eq,b.tail_eq]
    simp only [log_div h1.ne' h3.ne',log_div h3.ne' h1.ne',
      log_div h2.ne' h4.ne',log_div h4.ne' h2.ne']
    ring
  rw [Budget.decay,h,exp_add,exp_nat_mul,exp_nat_mul,exp_log (by positivity),
    exp_log (by positivity)]

def normalizer (b : Budget) := W b.K * W (b.N-b.K) * (√b.alpha * √(1-b.alpha))

theorem peak (ha : C.a ∈ Set.Ioo (0:ℝ) 1) (b : Budget) :
    bin b.N C.a b.K / b.N * normalizer b = W b.N * C.capScale b := by
  have h1 := b.alpha_pos
  have h2 := sub_pos.mpr b.alpha_lt
  have h3 := b.N_real
  have h4 := b.sqrt_pos
  have h : bin b.N C.a b.K = bin b.N b.alpha b.K * b.decay (C.capRate b.alpha) := by
    rw [rate ha,bin,bin,div_pow,div_pow]
    field_simp
  have he : bin b.N b.alpha b.K * normalizer b * b.N = W b.N * √b.N := by
    have hf := factor b
    rw [b.K_eq,b.tail_eq,sqrt_mul h1.le,sqrt_mul h2.le] at hf
    unfold normalizer
    rw [← hf]
    conv_lhs => arg 2;rw [← mul_self_sqrt h3.le]
    ring
  rw [h,Construction.capScale]
  change _ = W b.N * (b.decay (C.capRate b.alpha) / _)
  apply mul_right_cancel₀ h4.ne'
  rw [mul_assoc (W b.N),div_mul_eq_div_div,div_mul_cancel₀ _ h4.ne']
  have h' : bin b.N b.alpha b.K * normalizer b * √b.N = W b.N := by
    apply mul_right_cancel₀ h4.ne'
    rw [mul_assoc,mul_self_sqrt h3.le,he]
  rw [← h']
  ring

end Competing.Capacity
