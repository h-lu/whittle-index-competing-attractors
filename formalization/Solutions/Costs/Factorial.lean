module
public import Solutions.Costs.Multiplicity

/-! Elementary logarithmic factorial bounds by tangent inequalities.
The remainder at zero vanishes. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Real
namespace Competing
namespace Entropy

def rho (n : ℕ) := log n.factorial - s n + n

theorem rho_bounds (n : ℕ) : 0 ≤ rho n ∧ rho n ≤ 1 + log n := by
  induction n with
  | zero => simp [rho]
  | succ n ih =>
    have h0 : 0 < (n:ℝ)+1 := by positivity
    have h : rho (n+1) = rho n + log (n+1:ℝ) + s n - s (n+1:ℝ) + 1 := by
      simp only [rho,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,
        log_mul h0.ne' (by positivity : (n.factorial:ℝ) ≠ 0)]
      ring
    rw [h,Nat.cast_succ]
    constructor
    · have hx := s_tangent (Nat.cast_nonneg n) h0
      unfold s at hx ⊢
      linarith [ih.1]
    · rcases Nat.eq_zero_or_pos n with he|he
      · subst n; simp [rho]
      have hx := s_tangent h0.le (Nat.cast_pos.mpr he)
      unfold s at hx ⊢
      linarith [ih.2]

theorem rho_bound {n N : ℕ} (hn : n ≤ N) (hN : 0 < N) :
    |rho n| ≤ 3 * log (N+1:ℝ) := by
  have hl := log_plus (show 1 ≤ (N:ℝ) by exact_mod_cast hN)
  rw [abs_of_nonneg (rho_bounds n).1]
  refine (rho_bounds n).2.trans ?_
  rcases Nat.eq_zero_or_pos n with he|he
  · rw [he,Nat.cast_zero,log_zero]; linarith
  · have hx : (n:ℝ) ≤ N := by exact_mod_cast hn
    linarith [log_le_log (Nat.cast_pos.mpr he) (hx.trans (le_add_of_nonneg_right one_pos.le))]

end Entropy
namespace Word
open Entropy
variable {J : Type} [Fintype J] [DecidableEq J] {n N : ℕ} {c : J → ℕ}

theorem log_error (h : ∑ j, c j = n) {p : J → ℝ} (hp : ∀ j, 0 < p j) (hn : n ≤ N) (hN : 0 < N) :
    |log (weight n c p) + N * ((∑ j, (s ((c j:ℝ)/N) - (c j:ℝ)/N * log (p j))) - s ((n:ℝ)/N))| ≤
      (Fintype.card J + 1:ℝ) * (3 * log (N+1:ℝ)) := by
  have hN' : 0 < (N:ℝ) := by exact_mod_cast hN
  have hc : ∑ j, (c j:ℝ) = n := by exact_mod_cast h
  have h1 (a : ℝ) : N*s (a/N) = s a - a*log N := by
    rw [s_div,mul_div_cancel₀ _ hN'.ne']
  have h2 (a b : ℝ) : N*(a/N*b) = a*b := by rw [← mul_assoc,mul_div_cancel₀ _ hN'.ne']
  have ht : log (weight n c p) + N * ((∑ j, (s ((c j:ℝ)/N) - (c j:ℝ)/N * log (p j))) - s ((n:ℝ)/N))
      = rho n - ∑ j, rho (c j) := by
    rw [log_weight h hp]
    simp only [rho,mul_sub,mul_sum,h1,h2,sum_sub_distrib,sum_add_distrib,← sum_mul,hc]
    ring
  rw [ht,add_mul,one_mul,add_comm]
  refine (abs_sub ..).trans (add_le_add (rho_bound hn hN) ?_)
  refine (abs_sum_le_sum_abs ..).trans ?_
  have hb (j) : c j ≤ N :=
    (single_le_sum (f := c) (fun _ _ => Nat.zero_le _) (mem_univ j)).trans (h.trans_le hn)
  exact (sum_le_sum (fun j _ => rho_bound (hb j) hN)).trans_eq (by simp)

end Word
namespace Arm
variable {d : ℕ} {D : Arm d} {m l n : Counts d} {t : CountTable d} {b : Budget}

theorem tabProb_error (hP : D.positive) (hm : ValidCounts b m)
    (ht : NatTable (groups m (wCounts b m)) n t) :
    |log (D.tabProb m (wCounts b m) t) +
      b.N * D.tableCost (masses b.alpha (proportions b m)) (frequencies b.N t)| ≤
        3 * cells d * log (b.N+1:ℝ) := by
  have hg (i) : groups m (wCounts b m) i ≤ b.N := (single_le_sum
    (f := groups m (wCounts b m)) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans_eq
    (groups_total hm.wip_feasible)
  have hx (i) := Word.log_error (ht.row i) (p := (D.row i.1 i.2).ofLp)
    (hP i.1 i.2) (hg i) b.N_pos
  rw [tabProb_eq,log_prod (fun i _ => (Word.weight_pos (ht.row i) (hP i.1 i.2)).ne'),
    tableCost,hm.groups_eq,mul_sum,← sum_add_distrib]
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum fun i _ => hx i).trans_eq ?_)
  simp [CellRow,State,cells]
  ring

end Arm
end Competing
