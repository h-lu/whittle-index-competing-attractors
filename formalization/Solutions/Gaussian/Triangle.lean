module
public import Solutions.Gaussian.Error

/-! Exact normalization of the triangular weights, including the first and last raw dates of each period. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Function
open scoped Classical
namespace Competing

open Memory Memory.Node Colony
open Empirical
namespace Innovation
variable {m p N K t u : ℕ} {P : Plan m p}

variable {b : Budget} {η : ℝ}

variable {Ω : Type} {T : ℕ} {μ : Chance Ω} {h : P.Admissible} {X : Ω → ℕ → Row m p b.N}


open Real Filter Topology
variable {n L : ℕ} {e : ℝ}

theorem blocks {A : Type} [AddCommMonoid A] (f : ℕ → A) (n L : ℕ) :
    (∑ i ∈ range (n*L), f i) = ∑ j ∈ range n, ∑ r ∈ range L, f (j*L+r) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.succ_mul,sum_range_add,ih,sum_range_succ]

def factor (e : ℝ) (n j : ℕ) := (e / √n) * (((n:ℝ)-j) / n)
def triangle (e : ℝ) (n L i : ℕ) := factor e n (i/L)

theorem on_block (e : ℝ) (n j : ℕ) {r : ℕ} (hr : r < L) :
    triangle e n L (j*L+r) = factor e n j := by
  rw [triangle,add_comm,Nat.add_mul_div_right _ _ (by omega),Nat.div_eq_of_lt hr,zero_add]

theorem triangle_bound (he : 0 < e) (ht : t < n*L) :
    |triangle e n L t| ≤ e / √n := by
  have hl : 0 < L := Nat.pos_of_mul_pos_left (by omega : 0 < n*L)
  have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_mul_pos_right (by omega : 0 < n*L))
  have hi : ((t/L:ℕ):ℝ) < n := Nat.cast_lt.mpr ((Nat.div_lt_iff_lt_mul hl).mpr ht)
  rw [triangle,factor,abs_of_nonneg (by exact mul_nonneg (by positivity) (div_nonneg (sub_nonneg.mpr hi.le) hn.le))]
  exact mul_le_of_le_one_right (by positivity) ((div_le_one hn).mpr (sub_le_self _ (by positivity)))

theorem sum_squares (n : ℕ) :
    (∑ j ∈ range n, ((n:ℝ)-j)^2) = n*(n+1:ℝ)*(2*n+1)/6 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [sum_range_succ']
    simp only [Nat.cast_zero,Nat.cast_succ,add_sub_add_right_eq_sub,ih]
    ring

def correction (n : ℕ) := (1 + (n:ℝ)⁻¹) * (1 + (n:ℝ)⁻¹ / 2)

theorem correction_lim : Tendsto correction atTop (𝓝 1) := by
  have he : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  simpa using! (he.const_add 1).mul ((he.div_const 2).const_add 1)

theorem factor_sum (e : ℝ) (hn : 0 < n) :
    (∑ j ∈ range n, factor e n j ^ 2) = e^2/3 * correction n := by
  have hp : (0:ℝ) < n := Nat.cast_pos.mpr hn
  simp only [factor,mul_pow,div_pow,sq_sqrt hp.le,← mul_sum,← sum_div,sum_squares]
  unfold correction
  field_simp;ring

theorem aggregate {f : ℕ → ℝ} (he : ∀ j r, r < L → f (j*L+r) = f r) (e : ℝ)
    (hn : 0 < n) :
    (∑ i ∈ range (n*L), triangle e n L i ^ 2 * f i) =
      e^2 / 3 * correction n * ∑ r ∈ range L, f r := by
  rw [blocks,← factor_sum e hn,sum_mul]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun r hr => by rw [he j r (mem_range.mp hr),on_block _ _ _ (mem_range.mp hr)]

end Innovation
end Competing
