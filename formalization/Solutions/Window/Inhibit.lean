module
public import Solutions.Window.Directions

/-! Exact split of the sampled negative terms and lower bounds on
the remaining inhibition from any one date. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Competing.Memory
namespace Competing.Calendar
variable {n t u : ℕ} {v : ℕ → ℝ} {z : ℝ} {k : Step n} {B : Board n}

theorem g₁_ge (hz : z ∈ Set.Icc (0:ℝ) 1) : z ≤ g₁ z :=
  (read_of_mem hz).symm.trans_le (read_mono (by linarith [hz.1]))

theorem span_card (n) : Fintype.card (Step n) = span n := by
  rw [Fintype.card_fin,span_eq]

namespace Board

def damp (B : Board n) (k : Step n) (z : ℝ) :=
  if k ∈ samples n then 0 else B.φ k z

def loss (B : Board n) (v : ℕ → ℝ) (t : ℕ) := ∑ k, B.damp k (v (back t k))

def passive (B : Board n) (y : ℕ → ℝ) (t : ℕ) := ∑ k, B.ψ k (y (back t k))

theorem split_sum (B : Board n) (hv : ∀ k : Step n, v (back t k) ∈ Set.Icc (0:ℝ) 1) :
    ∑ k, B.φ k (v (back t k)) = B.loss v t - (1+2*(B.δ:ℝ))*mean n v t := by
  have hh (k : Step n) :
      B.φ k (v (back t k)) = B.damp k (v (back t k)) -
        (if k ∈ samples n then (B.α:ℝ) * v (back t k) else 0) := by
    rw [damp]
    split
    next h => rw [B.c_sample h,read_of_mem (hv k),zero_sub,neg_mul]
    rw [sub_zero]
  simp only [hh,sum_sub_distrib,sum_ite_mem,univ_inter,← mul_sum,mean,loss,Schedule.α]
  push_cast;ring

theorem damp_near (B : Board n) (ht : span n ≤ t)
    (ha : t ≡ back t k [MOD half n]) (z) : B.damp k z = 0 := by
  have hr := (reached (k := k) ht).reduce
  have he : residue k ≡ 0 [MOD half n] := Nat.ModEq.rfl.add_left_cancel (a := back t k)
    (by rw [add_zero]; exact hr.symm.trans ha)
  obtain ⟨l,hl⟩ := Nat.modEq_zero_iff_dvd.mp he
  have hb : residue k < 2 * half n := Nat.mod_lt _ (length_pos n)
  have hu : l < 2 := Nat.lt_of_mul_lt_mul_left (by rw [← hl,mul_comm];exact hb)
  rw [damp]
  split
  · rfl
  next hk =>
    interval_cases l
    · exact B.c_zero hk (by simpa using hl) z
    exact B.c_opposite (by simpa using hl) z

theorem damp_far (B : Board n) (ht : span n ≤ t)
    (ha : ¬ t ≡ back t k [MOD half n]) : B.damp k z = B.φ k z := by
  rw [damp,ite_eq_right]
  exact fun hk => ha (shrink (back_parent ht hk).same).symm

namespace Valid
variable (h : B.Valid)
include h

theorem delta : (B.δ:ℝ) ∈ Set.Ioo (0:ℝ) (1/10000) := by
  exact ⟨Rat.cast_pos.mpr h.small.pos,by simpa using (Rat.cast_lt (K := ℝ)).mpr h.small.small⟩

theorem eta : (B.η:ℝ) ∈ Set.Ioo (0:ℝ) (1/1000000) := by
  have h1 : (B.lam:ℝ) < 1 := by exact_mod_cast h.small.thin
  rw [Schedule.η];push_cast;constructor <;> linarith [h.lam]

theorem levels (i) : (B.level i:ℝ) ∈ Set.Ioo (33/4:ℝ) (35/4) := by
  constructor
  · simpa using (Rat.cast_lt (K := ℝ)).mpr (h.small.levels i).1
  simpa using (Rat.cast_lt (K := ℝ)).mpr (h.small.levels i).2

theorem damp_bounds (k : Step n) (hz : z ∈ Set.Icc (0:ℝ) 1) :
    B.damp k z ∈ Set.Icc (0:ℝ) z := by
  rw [damp]
  split
  · exact ⟨le_rfl,hz.1⟩
  next hk =>
    have h1 : 0 ≤ clip (1/5) z := le_min (by norm_num) (le_max_right ..)
    have h2 : 0 ≤ clip (4/5) (z-1/5) := le_min (by norm_num) (le_max_right ..)
    have h3 (a) : 0 ≤ (B.slope a k:ℝ) := Rat.cast_nonneg.mpr (h.small.other a hk)
    have h4 (a) : (B.slope a k:ℝ) ≤ 1 := by
      exact_mod_cast (show B.slope a k ≤ 1 by linarith [(abs_le.mp (h.small.bound a k)).2])
    rw [φ]
    exact ⟨add_nonneg (mul_nonneg h1 (h3 _)) (mul_nonneg h2 (h3 _)),
      (add_le_add (mul_le_of_le_one_right h1 (h4 _)) (mul_le_of_le_one_right h2 (h4 _))).trans_eq
        ((c_add _).trans (read_of_mem hz))⟩

theorem loss_nonneg (hv : ∀ k : Step n, v (back t k) ∈ Set.Icc (0:ℝ) 1) :
    0 ≤ B.loss v t := sum_nonneg fun k _ => (h.damp_bounds _ (hv k)).1

theorem loss_direct (hz : z ∈ Set.Icc (0:ℝ) 1) {j : Fin n} (hk : residue k = slot j.succ) :
    z/1000 ≤ B.φ k z := by
  rw [B.c_direct hk,apply_ite Rat.cast];push_cast
  have h1 := g₁_ge hz
  have h2 := (h.levels j).1
  have h3 : 0 ≤ (if B.ext j then (12:ℝ)*B.lam else 0) * g₂ z :=
    mul_nonneg (by split;exact mul_nonneg (by norm_num) h.lam.le;exact le_rfl) (read_le _).1
  nlinarith [mul_nonneg (sub_nonneg.mpr h2.le) (le_trans hz.1 h1),hz.1]

theorem strong_loss (ht : span n ≤ t)
    (hv : ∀ k : Step n, v (back t k) ∈ Set.Icc (0:ℝ) 1)
    (hu : t-span n ≤ u) (hlt : u < t) (hs : strong n t u) :
    v u / 1000 ≤ B.loss v t := by
  obtain ⟨k,rfl⟩ := window_step ht hu hlt
  refine le_trans ?_ (single_le_sum (f := fun k => B.damp k (v (back t k)))
    (fun k _ => (h.damp_bounds _ (hv k)).1) (mem_univ k))
  rw [B.damp_far ht hs.1]
  rcases hs.lag_kind (reached ht) with ⟨j,hj⟩|ho
  · exact h.loss_direct (hv k) hj
  rw [B.c_blank ho,read_of_mem (hv k)]
  linarith [(hv k).1]

theorem pair_loss (ht : span n ≤ t)
    (hv : ∀ k : Step n, v (back t k) ∈ Set.Icc (0:ℝ) 1)
    {τ : ℝ} (hτ : 0 ≤ τ)
    (hs : ∀ k : Step n, ¬ t ≡ back t k [MOD half n] → v (back t k) ≤ τ) :
    B.loss v t ≤ span n * τ := by
  have hh (k : Step n) : B.damp k (v (back t k)) ≤ τ := by
    by_cases ha : t ≡ back t k [MOD half n]
    · rw [B.damp_near ht ha];exact hτ
    exact (h.damp_bounds k (hv k)).2.trans (hs k ha)
  simpa only [loss,sum_const,nsmul_eq_mul,card_univ,span_card] using sum_le_sum (s := univ) fun k _ => hh k

end Valid
end Board
end Competing.Calendar
