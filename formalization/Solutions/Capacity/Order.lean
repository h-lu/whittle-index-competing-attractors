module
public import Solutions.Capacity.Peak

/-! Uniform order of the exact shortfall for quotas in J. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter Topology Real Finset
open scoped Classical
namespace Competing
open Capacity Candidate
variable {d : ℕ} {C : Construction d} {b : Budget} {c : ℝ}

theorem Construction.capScale_pos (C : Construction d) (b : Budget) : 0 < C.capScale b :=
  div_pos (exp_pos _) (mul_pos b.N_real b.sqrt_pos)

namespace Capacity

theorem normal (hc : 0 < c) (h : c ≤ b.alpha) (h' : c ≤ 1-b.alpha) :
    normalizer b ∈ Set.Icc (lowW^2*c) (highW^2) := by
  have h1 := W_bounds b.pos
  have h2 := W_bounds (Nat.sub_pos_of_lt b.lt)
  have hh : √b.alpha * √(1-b.alpha) ∈ Set.Icc c 1 := by
    refine ⟨?_,(mul_le_mul (sqrt_le_one.mpr b.alpha_lt.le)
      (sqrt_le_one.mpr (sub_le_self _ b.alpha_pos.le)) (sqrt_nonneg _) zero_le_one).trans_eq (one_mul _)⟩
    exact (mul_self_sqrt hc.le).symm.trans_le
      (mul_le_mul (sqrt_le_sqrt h) (sqrt_le_sqrt h') (sqrt_nonneg _) (sqrt_nonneg _))
  have ha := low_pos.le
  have hb := high_pos.le
  exact ⟨mul_le_mul (by rw [sq]; exact mul_le_mul h1.1 h2.1 ha (ha.trans h1.1))
    hh.1 hc.le (mul_nonneg (ha.trans h1.1) (ha.trans h2.1)),
    (mul_le_of_le_one_right (mul_nonneg (ha.trans h1.1) (ha.trans h2.1)) hh.2).trans
      (by rw [sq];exact mul_le_mul h1.2 h2.2 (ha.trans h2.1) hb)⟩

theorem peak_bounds (ha : C.a ∈ Set.Ioo (0:ℝ) 1) (hc : 0 < c) (h : c ≤ b.alpha)
    (h' : c ≤ C.a-b.alpha) :
    bin b.N C.a b.K / b.N ∈ Set.Icc (lowW/highW^2 * C.capScale b)
      (highW/(lowW^2*c) * C.capScale b) := by
  have hh := normal hc h (show c ≤ 1-b.alpha by linarith [ha.2])
  have hk := (div_pos (bin_pos ha b.lt.le) b.N_real).le
  have he := peak ha b
  have hs := W_bounds b.N_pos
  have hl := low_pos
  have hu := high_pos
  constructor
  · rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    exact (mul_le_mul_of_nonneg_right hs.1 (C.capScale_pos b).le).trans
      (he.symm.trans_le (mul_le_mul_of_nonneg_left hh.2 hk))
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  exact (mul_le_mul_of_nonneg_left hh.1 hk).trans
    (he.trans_le (mul_le_mul_of_nonneg_right hs.2 (C.capScale_pos b).le))

end Capacity

namespace Candidate.prices

theorem a_mem (hp : prices C) (hj : C.J.nontrivial) : C.a ∈ Set.Ioo (0:ℝ) 1 := by
  have h1 := hp.2.2.2.2.2.2.2 C.J.left ⟨le_rfl,by exact_mod_cast hj.2.1.le⟩
  exact ⟨(Rat.cast_pos.mpr hj.1).trans h1.1,hp.2.2.2.2.1⟩

theorem margin (hp : prices C) (hj : C.J.nontrivial) :
    ∃ c : ℝ, 0 < c ∧ ∀ q ∈ C.J.closed, c ≤ q ∧ c ≤ C.a - q := by
  have h1 := hp.2.2.2.2.2.2.2 C.J.right ⟨by exact_mod_cast hj.2.1.le,le_rfl⟩
  refine ⟨_,lt_min (Rat.cast_pos (K := ℝ) |>.mpr hj.1) (sub_pos.mpr h1.1),fun _ hq =>
    ⟨(min_le_left ..).trans hq.1,(min_le_right ..).trans (sub_le_sub_left hq.2 _)⟩⟩

theorem order (hp : prices C) (hj : C.J.nontrivial) :
    ∃ l u : ℝ, 0 < l ∧ 0 < u ∧ ∀ b : Budget, b.alpha ∈ C.J.closed →
      l*C.capScale b ≤ C.shortage b ∧ C.shortage b ≤ u*C.capScale b := by
  obtain ⟨c,hc,hh⟩ := hp.margin hj
  have ha := hp.a_mem hj
  have hv := sub_pos.mpr ha.2
  have hl := low_pos
  have hu := high_pos
  refine ⟨c*(1-C.a)*(lowW/highW^2),highW/(lowW^2*c)/c^2,by positivity,by positivity,?_⟩
  intro b hq
  obtain ⟨h,h'⟩ := hh _ hq
  obtain ⟨h₁,h₂⟩ := Construction.shortage_bounds ha b hc h'
  obtain ⟨h₃,h₄⟩ := peak_bounds ha hc h h'
  constructor
  · rw [mul_assoc (c*(1-C.a))]
    rw [mul_div_assoc] at h₁
    exact (mul_le_mul (mul_le_mul_of_nonneg_right h hv.le) h₃
      (mul_nonneg (by positivity) (C.capScale_pos _).le) (mul_nonneg b.alpha_pos.le hv.le)).trans h₁
  exact h₂.trans ((div_le_div_of_nonneg_right h₄ (sq_nonneg _)).trans_eq (by ring))

end Candidate.prices
end Competing
