module
public import Solutions.Chance.Projection

/-! Quota comparisons by deterministic deletion of label blocks. A robust
increase in the success event buys a fixed linear improvement of its exponent. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Function
open scoped Classical
namespace Competing
namespace Chance
variable {X Y Z I J : Type}

open Real
variable {N k : ℕ} {θ c : ℝ}

def color (hk : 0 < k) (i : Fin N) : Fin k := ⟨i.val%k,Nat.mod_lt _ hk⟩

theorem fiber (hk : 0 < k) (j : Fin k) :
    #{i : Fin N | color hk i = j} ≤ N/k + 1 := by
  apply le_trans _ (card_range _).le
  apply card_le_card_of_injOn (fun i : Fin N => i.val / k)
  · intro i _
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right i.isLt.le))
  intro i hi l hl he
  have hd : i.val%k = l.val%k := congrArg Fin.val
    ((mem_filter.mp hi).2.trans (mem_filter.mp hl).2.symm)
  change i.val / k = l.val / k at he
  apply Fin.ext
  rw [← Nat.div_add_mod i.val k,← Nat.div_add_mod l.val k,hd,he]

theorem partition (hθ : 0 < θ) (ht : θ ≤ 1) (hn : 2 ≤ θ*N) :
    ∃ (k : ℕ) (a : Fin N → Fin k), 1 < k ∧ k*θ ≤ 3 ∧
      ∀ j, (#{i | a i = j}:ℝ) ≤ θ*N := by
  let k := ⌈2 / θ⌉₊
  have h : 2 ≤ k*θ := (div_le_iff₀ hθ).mp (Nat.le_ceil _)
  have h' : (1:ℝ) < k := by nlinarith [mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α := ℝ) k)]
  have hk : 1 < k := by exact_mod_cast h'
  have hk₀ := lt_trans Nat.zero_lt_one hk
  refine ⟨k,color hk₀,hk,?_,fun j => ?_⟩
  · have hu : (k:ℝ) < 2/θ + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith [(lt_div_iff₀ hθ).mp (show (k:ℝ)-1 < 2/θ by linarith)]
  have hb : ((N/k:ℕ):ℝ)*k ≤ N := by exact_mod_cast Nat.div_mul_le_self N k
  have hh : (#{i : Fin N | color hk₀ i = j}:ℝ) ≤ ((N/k:ℕ):ℝ)+1 := by exact_mod_cast fiber hk₀ j
  linarith [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) (N/k)),
    mul_le_mul_of_nonneg_left hb hθ.le]

theorem strict (μ : Fin N → Chance X) (x : Fin N → X) {p r : (Fin N → X) → Prop}
    (hθ : 0 < θ) (ht : θ ≤ 1) (hn : 2 ≤ θ*N) (hc : 0 ≤ c)
    (h : ∀ (s : Finset (Fin N)), (s.card:ℝ) ≤ θ*N → ∀ y z, p y →
      (∀ i ∉ s, y i = z i) → r z)
    (hr : (over μ univ x).pr r ≤ exp (-c*N)) :
    (over μ univ x).pr p ≤ (over μ univ x).pr r * exp (-(θ*c/3)*N) := by
  obtain ⟨k,a,hk,hk',ha⟩ := partition hθ ht hn
  have hb := block μ univ x a p (r := r) (by simpa) fun j y z hp he =>
    h _ (ha j) y z hp fun i hi => he i (fun h' => hi (mem_filter.mpr ⟨mem_univ _,h'⟩))
  rw [Fintype.card_fin] at hb
  have hl : 0 < k - 1 := by omega
  have hu : ((k-1:ℕ):ℝ)*θ ≤ 3 := by
    rw [Nat.cast_sub hk.le,Nat.cast_one];linarith
  have hd : (over μ univ x).pr r ≤ exp (-(θ*c/3)*N) ^ (k-1) := by
    rw [← exp_nat_mul]
    apply hr.trans (exp_le_exp.mpr _)
    linarith [mul_le_mul_of_nonneg_right hu (mul_nonneg hc (Nat.cast_nonneg (α := ℝ) N))]
  rw [← pow_le_pow_iff_left₀ (pos ..) (mul_nonneg (pos ..) (exp_pos _).le) hl.ne',mul_pow]
  refine hb.trans ?_
  calc
    _ = (over μ univ x).pr r ^ (k-1) * (over μ univ x).pr r := by
      rw [← pow_succ,Nat.sub_add_cancel hk.le]
    _ ≤ _ := mul_le_mul_of_nonneg_left hd (pow_nonneg (pos ..) _)

end Chance
end Competing
