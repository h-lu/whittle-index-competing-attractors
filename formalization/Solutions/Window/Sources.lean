module
public import Solutions.Window.Residues

/-! Identify the source marker of every high reading from the
inhibitory input alone. This also handles two fully active opposite
markers, whose combined contribution at a blank is at most eight. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset
namespace Competing.Calendar
variable {n a b s t u r m : ℕ} {c β κ τ : ℝ} {B : Board n} {v y : ℕ → ℝ}

theorem short_damp (h : B.Valid) (hr : r < half n) (hr' : 0 < r)
    (hs : ∀ k : Step n, τ < B.damp k (v (back t k)) → residue k ≡ r [MOD half n])
    (hd : ∀ k : Step n, ∀ i : Fin n, residue k = slot i.succ → v (back t k) ≤ 14/100) :
    B.loss v t ≤ span n * τ + 8 := by
  by_cases ht : 0 ≤ τ
  · rcases mode_cases n r with hz|hh|⟨i,hi⟩|⟨i,hi⟩|ho
    · omega
    · omega
    · refine le_trans (residue_budget (n := n) (r := r)
        (D := fun k => B.damp k (v (back t k))) hr' hr (by norm_num : (0:ℝ) ≤ 7)
        (by norm_num : (0:ℝ) ≤ 1/1000) ht ?_) (by linarith)
      intro k hk
      rcases residue_pair hr (hs k hk) with he|he
      · exact Or.inl ⟨he,h.small_direct (hd k i (he.trans hi)) (he.trans hi)⟩
      exact Or.inr ⟨he,h.small_weak (he.trans (congrArg (half n + ·) hi))⟩
    · omega
    · have hw : mode n (half n+r) = .other := by
        rcases mode_cases n (half n+r) with hz|hh|⟨i,hi⟩|⟨i,hi⟩|ho'
        · omega
        · omega
        · have := slot_lt i.succ;omega
        · rw [Nat.add_left_cancel hi,mode_direct] at ho; contradiction
        exact ho'
      have hh (k : Step n) (hp : 0 < residue k) (he : mode n (residue k) = .other) :
          B.damp k (v (back t k)) ≤ 4/2000 := by
        rw [B.damp_positive hp,B.c_blank he];linarith [(read_le (v (back t k))).2]
      refine le_trans (residue_budget (D := fun k => B.damp k (v (back t k)))
        hr' hr (by norm_num : (0:ℝ) ≤ 4) (by norm_num : (0:ℝ) ≤ 4) ht ?_) (by linarith)
      intro k hk
      rcases residue_pair hr (hs k hk) with he|he
      · exact Or.inl ⟨he,hh _ (by omega) (by rw [he,ho])⟩
      exact Or.inr ⟨he,hh _ (by omega) (by rw [he,hw])⟩
  have hk : lagAt n 0 ∈ samples n := mem_image_of_mem _ (mem_univ _)
  have hv := hs (lagAt n 0) (by rw [Board.damp,ite_eq_left hk];exact lt_of_not_ge ht)
  rw [show residue (lagAt n 0) = 0 from Nat.mod_eq_zero_of_dvd (sampled hk)] at hv
  exact (hr'.ne' (hv.eq_of_lt_of_lt (half_pos _) hr).symm).elim

namespace Track
variable (h : Track B v y a b c β κ) (f : Stable B κ τ m)
include h f

theorem high (ht : a + settle n m ≤ t) (hb : t ≤ b) (hy : 81/10 ≤ y t) :
    ∃ k : Step n, ∃ i : Fin n, residue k = slot i.succ ∧ 14/100 < v (back t k) := by
  have hw := window_le n
  unfold settle at ht
  have h1 : a + span n ≤ t := by omega
  have hl : span n * τ + 8 < B.loss v t := by
    have hh := (abs_le.mp (h.sandwich h1 hb)).2
    have he := (h.small f).1
    unfold Board.tol at he
    linarith [(h.means h1 hb).1,h.err]
  obtain ⟨j,hj⟩ : ∃ k : Step n, τ < B.damp k (v (back t k)) := by
    by_contra! hv
    have hu := sum_le_sum (s := univ) fun k _ => hv k
    rw [sum_const,nsmul_eq_mul,card_univ,span_card] at hu
    unfold Board.loss at hl;linarith
  have hp := B.damp_strict (f.fine.positive.trans hj)
  by_contra! he
  apply hl.not_ge
  refine short_damp h.valid (Nat.mod_lt _ (half_pos _)) hp ?_ he
  intro k hk
  have h2 := back_bounds t k (by omega)
  have h3 := back_bounds t j (by omega)
  have hv (i : Step n) := (h.valid.damp_bounds i (h.history h1 hb i)).2
  exact (residue_half (by omega : span n ≤ t) (h.paired f.fine (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (hk.le.trans (hv k))
    (hj.le.trans (hv j)))).trans (Nat.mod_modEq ..).symm

end Track
end Competing.Calendar
