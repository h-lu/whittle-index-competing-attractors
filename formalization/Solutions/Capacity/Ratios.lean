module
public import Solutions.Pulse.Fast

/-! Binomial weights below the quota. The ratio at the last step is
bounded below, and all preceding ratios are bounded away from one. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter Topology Real Finset
open scoped Classical
namespace Competing

theorem Budget.K_eq (b : Budget) : (b.K:ℝ) = b.alpha*b.N :=
  (div_mul_cancel₀ _ b.N_real.ne').symm

theorem Budget.tail_eq (b : Budget) : ((b.N-b.K:ℕ):ℝ) = (1-b.alpha)*b.N := by
  rw [Nat.cast_sub b.lt.le,b.K_eq];ring

namespace Capacity
variable {a c : ℝ} {N j : ℕ} {b : Budget}

def bin (N : ℕ) (a : ℝ) (j : ℕ) : ℝ := N.choose j * a^j * (1-a)^(N-j)

theorem bin_pos (ha : a ∈ Set.Ioo (0:ℝ) 1) (hj : j ≤ N) : 0 < bin N a j :=
  mul_pos (mul_pos (Nat.cast_pos.mpr (Nat.choose_pos hj)) (pow_pos ha.1 _))
    (pow_pos (sub_pos.mpr ha.2) _)

theorem bin_step (a : ℝ) (hj : j < N) :
    bin N a j * ((N-j:ℕ)*a) = bin N a (j+1) * ((j+1:ℕ)*(1-a)) := by
  have he : (N.choose (j+1):ℝ) * (↑(j+1:ℕ):ℝ) =
      (N.choose j:ℝ) * (↑(N-j:ℕ):ℝ) := by exact_mod_cast Nat.choose_succ_right_eq N j
  unfold bin
  rw [show (1-a)^(N-j) = (1-a)^(N-(j+1))*(1-a) by
    rw [← pow_succ,show N-(j+1)+1 = N-j by omega]]
  rw [pow_succ a]
  linarith [congrArg (fun x => x*a^j*a*(1-a)^(N-(j+1))*(1-a)) he]

theorem bin_upper (ha : a ∈ Set.Ioo (0:ℝ) 1) (h0 : 0 ≤ c) (hc : c ≤ a-b.alpha) (hj : j < b.K) :
    bin b.N a j ≤ (1-c)*bin b.N a (j+1) := by
  have hn := b.N_real
  have hn' := hj.trans b.lt
  have hv := ha.1
  have h1 : (↑(j+1:ℕ):ℝ) ≤ b.alpha*b.N := by rw [← b.K_eq];exact_mod_cast hj
  have h2 : ((b.N-j:ℕ):ℝ)*a ≤ b.N :=
    (mul_le_of_le_one_right (by positivity) ha.2.le).trans (Nat.cast_le.mpr (Nat.sub_le ..))
  have h3 : 0 < ((b.N-j:ℕ):ℝ)*a := mul_pos (Nat.cast_pos.mpr (Nat.sub_pos_of_lt hn')) hv
  apply le_of_mul_le_mul_right _ h3
  rw [bin_step a hn',mul_comm (1-c),mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (bin_pos ha (Nat.succ_le_of_lt hn')).le
  have h4 := mul_le_mul_of_nonneg_right (show (j:ℝ) ≤ ↑(j+1:ℕ) by norm_cast;omega) hv.le
  have h5 := mul_le_mul_of_nonneg_right hc h3.le
  have h6 := mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr (show b.alpha ≤ a by linarith))
  rw [Nat.cast_sub hn'.le] at h5 h6 ⊢
  linarith

theorem bin_lower (ha : a ∈ Set.Ioo (0:ℝ) 1) (b : Budget) :
    b.alpha*(1-a)*bin b.N a b.K ≤ bin b.N a (b.K-1) := by
  have hpos := b.pos
  have ht := b.lt
  have hj : b.K-1 < b.N := by omega
  have he := bin_step a hj
  rw [Nat.sub_add_cancel hpos,b.K_eq] at he
  have h1 : ((b.N-(b.K-1):ℕ):ℝ)*a ≤ b.N :=
    (mul_le_of_le_one_right (by positivity) ha.2.le).trans (Nat.cast_le.mpr (Nat.sub_le ..))
  apply le_of_mul_le_mul_right _ b.N_real
  linarith [mul_le_mul_of_nonneg_left h1 (bin_pos ha hj.le).le]

end Capacity
end Competing
