module
public import Solutions.Rates.AllCells
public import Solutions.Passage.Queries

/-! The second passage calculation makes a visit within one short block
cheap enough that all the required blocks fit in the first horizon. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Real Finset
open scoped Classical
namespace Competing
variable {d n : ℕ} {D : Arm d} {b : Budget} {q γ e M τ δ : ℝ}

theorem Arm.Accurate.card (h : D.Accurate b δ τ) (hP : D.positive)
    (hs : τ/4 ≤ e) : (Fintype.card (Cell d b):ℝ)+1 ≤ b.decay (-e) := by
  have h1 : (Fintype.card (Cell d b):ℝ) ≤ exp (d * Real.log (b.N+1:ℝ)) := by
    rw [exp_nat_mul,exp_log (by positivity)]
    exact_mod_cast Cell.card_le d b
  have hb : (1:ℝ) ≤ exp (d * Real.log (b.N+1:ℝ)) :=
    one_le_exp_iff.mpr (mul_nonneg (Nat.cast_nonneg _) (log_nonneg (by linarith [b.one_le])))
  rw [Budget.decay_neg]
  apply le_trans (b := exp (d*Real.log (b.N+1:ℝ)) * exp (Real.log (b.N+1:ℝ)))
  · rw [exp_log (by positivity)]
    nlinarith [b.one_le]
  · rw [← exp_add,exp_le_exp]
    have ht := (div_le_iff₀ b.N_real).mp (h.log.trans hs)
    linarith [mul_nonneg (stepConstant_pos hP).le
      (show 0 ≤ Real.log (b.N+1:ℝ) from log_nonneg (by linarith [b.one_le]))]

theorem blocks_fit (hg : 0 < γ) (hm : 4*M ≤ (γ/4)^2*b.N)
    (hn : 2*((n:ℝ)+1) ≤ γ/2*b.N) :
    ∃ k : ℕ, (n+1)*k + 1 ≤ horizon b γ ∧ b.decay (γ/4) * k ≥ b.N * M := by
  let a := γ/2*b.N
  let k := ⌈exp a⌉₊
  have ha : 0 ≤ a := by unfold a; positivity
  have hv : 1 ≤ exp a := one_le_exp_iff.mpr ha
  have hl : exp a ≤ (k:ℝ) := Nat.le_ceil _
  have hu : (k:ℝ) ≤ 2*exp a := by linarith [show (k:ℝ) < exp a + 1 from Nat.ceil_lt_add_one (exp_pos _).le]
  refine ⟨k,Nat.le_floor ?_,?_⟩
  · push_cast
    have hh : 2*((n:ℝ)+1)+1 ≤ exp a := (add_le_add_left hn _).trans (add_one_le_exp _)
    rw [show γ*b.N = a+a by unfold a; ring,exp_add]
    linarith [mul_le_mul_of_nonneg_right hh (exp_pos a).le,
      mul_le_mul_of_nonneg_left hu (show 0 ≤ (n:ℝ)+1 by positivity)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hl (b.decay_pos _).le)
  let u := γ/8*b.N
  rw [Budget.decay,← exp_add,show -(b.N:ℝ)*(γ/4)+a = u+u by unfold a u; ring,exp_add]
  have he : u ≤ exp u := by linarith [add_one_le_exp u]
  have hu' : 0 ≤ u := by unfold u; positivity
  apply le_trans _ (mul_self_le_mul_self hu' he)
  unfold u
  linarith [mul_le_mul_of_nonneg_right hm b.N_real.le]

theorem FinChain.no_visit {X : Type*} [Fintype X] [DecidableEq X] (Q : FinChain X)
    {S : X → Prop} (hg : 0 < γ) (hm : 4*M ≤ (γ/4)^2*b.N)
    (hn : 2*((n:ℝ)+1) ≤ γ/2*b.N)
    (h : ∀ i, ∃ j, S j ∧ b.decay (γ/4) ≤ Q.hit j n i) :
    ∃ t, t+1 ≤ horizon b γ ∧ ∀ i, Q.avoid S t i ≤ b.decay M := by
  obtain ⟨k,hk,hv⟩ := blocks_fit hg hm hn
  refine ⟨_,hk,fun i => (Q.avoid_blocks S h k i).trans (exp_le_exp.mpr ?_)⟩
  linarith

namespace Alg.PassPack.check
variable {R : Domain d} {w : PassPack} (hw : w.check D R e)
include hw

theorem sandwich (hD : D.Stochastic) (hP : D.positive) (hR : R.valid D)
    (hq : q ∈ R.set) (hN : w.N ≤ b.N) (hd : |b.alpha - q| < w.δ)
    (x y : Cell d b) :
    b.decay (D.gridCost q x y + e) ≤ (Arm.wChain hD b).hit y w.n x ∧
    (Arm.wChain hD b).hit y (horizon b w.γ) x ≤ b.decay (D.gridCost q x y - e) := by
  have hs := (hw.compress hD hP hR hq).sandwich hD hP (hw.accurate hP hN) hd
    (Rat.cast_pos.mpr hw.γpos) (by simp [γ]) (hw.large hN) x.valid y.valid
  rw [← Arm.byTime_hit,← Arm.byTime_hit]
  exact ⟨hs.1,hs.2.2⟩

theorem visit (hD : D.Stochastic) (hP : D.positive) (hR : R.valid D)
    (hq : q ∈ R.set) (hN : w.N ≤ b.N) (hd : |b.alpha - q| < w.δ)
    (r : D.Reps q b) (he : 2*e ≤ γ/4) (x : Cell d b) :
    ∃ y, r.set y ∧ b.decay (γ/4) ≤ (Arm.wChain hD b).hit y w.n x := by
  have hc := (hw.compress hD hP hR hq).gridChange hD hP (hw.accurate hP hN)
  obtain ⟨y,hy,hh⟩ := r.cheap (hR.finite hq) hD hP hc x
  exact ⟨y,hy,(b.decay_anti.antitone (by linarith : D.gridCost q x y + e ≤ γ/4)).trans
    (hw.sandwich hD hP hR hq hN hd x y).1⟩

end Alg.PassPack.check
end Competing
