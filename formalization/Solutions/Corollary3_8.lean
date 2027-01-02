module
public import Solutions.Split.Slow

/-! At a strict split, distinguish an isolated winner, a beaten root
and a tie at the minimum. The two subtractions use the same price. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Filter Topology
open scoped Classical
namespace Competing
variable {d : ℕ} {D : Arm d} {A : RationalArm d} {B : Sizes}
  {p : V d} {i : State d} {q ν : ℝ}

theorem Arm.comparison_cases (hD : D.Stochastic) (hf : D.finiteChain q)
    (hp : D.Fixed q p) : D.sole q p ∨ D.beaten q p ∨ D.tied q p := by
  by_cases hb : D.beaten q p
  · exact Or.inr (Or.inl hb)
  have hm : D.minimizing q {p} :=
    ⟨hp.orbit,le_antisymm (not_lt.mp (fun h => hb ((beaten.iff hp hf hD).mpr h)))
      (u_nonneg hf hD hp.orbit)⟩
  by_cases ht : D.tied q p
  · exact Or.inr (Or.inr ht)
  left
  intro E hE hne
  by_contra! h
  exact ht ⟨hm,E,⟨hE,le_antisymm (by rw [hm.le]; exact sub_nonpos.mpr h) (u_nonneg hf hD hE)⟩,hne⟩

namespace RationalArm.good
variable (h : A.good) (hq : inDomain A.real q) (hp : A.real.Fixed q p)
  (ht : A.real.tied q p) (hi : splitAt q p i) (hB : along B q)
  (ι : (n : ℕ) → Initial d (B n))
include h hq hp ht

theorem witness_site (hv : A.real.relaxed q = (A.real.gh ν).1 + ν*q) :
    ∃ x, simplex x ∧ A.real.rate q x = 0 ∧ 0 < A.real.residualAt q ν x := by
  obtain ⟨E,hE,hne⟩ := ht.2
  have hL := h.orbit_loss hq.inside (hq.finite.periodic h.1) hE.1
    (by rwa [← (h.fixed_iff hq.inside p).mp hp])
  have hh : 0 < ∑ x ∈ E, A.real.residualAt q ν x := by
    rw [hE.1.sum_residual h.1 (Set.Ioo_subset_Icc_self hq.inside) hv]
    exact mul_pos (Nat.cast_pos.mpr (card_pos.mpr hE.1.nonempty)) hL
  by_contra! hn
  exact hh.not_ge (sum_nonpos fun x hx => hn x (hE.1.simplex h.1 hx)
    ((hE.1.rate_eq hq.finite h.1 h.pos hx).trans hE.2))

include hi hB

theorem tie_gaps :
    expSmall B (fun n => A.real.lossOpt (B n) (ι n)) ∧
    slow B (fun n => A.real.gap (B n) (ι n)) := by
  obtain ⟨ν,hν⟩ := h.price hq.inside
  have he := h.hard_exp hq hp hi ht.1 hν hB ι
  refine ⟨he.mono (.of_forall fun n => (Arm.priceLoss_bounds h.standard ν (ι n)).2),?_⟩
  obtain ⟨x,hx,hz,hv⟩ := h.witness_site hq hp ht hν
  obtain ⟨y,hy⟩ := hx.approxCells hB
  have hs := h.zero_atom hq hx hz hB ι hy
  have hr := ((A.real.residual_continuous ν).tendsto (q,x)).comp (hB.2.prodMk_nhds hy)
  refine hs.sub hB he (half_pos hv) ?_
  filter_upwards [hr.eventually (lt_mem_nhds (half_lt_self hv))] with n hn
  have hm : A.real.residualAt q ν x / 2 * A.real.massAt (ι n) (y n) ≤
      A.real.mean (ι n) (A.real.residualAt (B n).alpha ν) := by
    rw [mul_comm]
    have hs' := Arm.atom_balanced h.1 (ι n)
    exact (mul_le_mul_of_nonneg_left (le_of_lt hn) (hs'.1 (y n))).trans
      (single_le_sum (f := fun j : Cell d (B n) => A.real.massAt (ι n) j *
        A.real.residualAt (B n).alpha ν (Cell.pt j))
        (fun j _ => mul_nonneg (hs'.1 _) (Arm.residualAt_nonneg h.standard _ _ j.simplex))
        (mem_univ (y n)))
  rw [Arm.mean_residual h.1] at hm
  rw [Arm.priceLoss,Arm.gap]
  linarith

omit hq hp ht hi hB in
theorem gap_bdd :
    ∃ C, ∀ᶠ n in atTop, A.real.gap (B n) (ι n) ≤ C := by
  obtain ⟨C,_,hc⟩ := Arm.residual_upper h.standard 0
  refine ⟨C,.of_forall fun n => ?_⟩
  have hs := Arm.atom_balanced h.1 (ι n)
  have hu : A.real.mean (ι n) (A.real.residualAt (B n).alpha 0) ≤ C :=
    Competing.mean_upper hs.1 hs.2.1 (fun j => hc _ _ j.simplex)
  rw [Arm.mean_residual h.1] at hu
  have hh := (Arm.priceLoss_bounds h.standard 0 (ι n)).1
  rw [Arm.priceLoss] at hh
  rw [Arm.gap]
  linarith

end RationalArm.good

theorem Solution.proves_corollary3_8 : Candidate.corollary3_8 := by
  rintro d A h D q hq p hp ⟨i,hi⟩ B hB ι
  refine ⟨⟨fun he => ?_,h.sole_exp hq hp hi hB ι⟩,fun ht => ?_⟩
  · rcases Arm.comparison_cases h.1 hq.finite hp with hs|hb|ht
    · exact hs
    · have hl := (proves_corollary3_7.2 d A h q hq p hp B hB ι).2.2.2.2.2.2 hb
      have hz := he.tendsto hB (.of_forall fun n => (Arm.gap_bounds h.1 _ (ι n)).2.1)
      exact (hl.ne hz.liminf_eq.symm).elim
    exact ((h.tie_gaps hq hp ht hi hB ι).2.not_exp he).elim
  obtain ⟨hl,hs⟩ := h.tie_gaps hq hp ht hi hB ι
  obtain ⟨_,hb⟩ := h.gap_bdd ι
  exact ⟨hl,hs.positive,hs.log_limit hB hb⟩

end Competing
