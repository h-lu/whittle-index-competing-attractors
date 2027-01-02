module
public import Solutions.Neutral.Contract

/-! A split at the neutral state forces use of reference rows. This
identifies the exact count kernel even when the two budgets differ. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset
open scoped Classical
namespace Competing
open Support
variable {d : ℕ} {q : ℝ} {x : V d} {C : Construction d} {b b' : Budget}
  {m : Counts d} {Q : FinChain (State d)}

theorem split_iff {i : State d} (hx : simplex x) :
    splitAt q x i ↔ before x i < q ∧ q < through x i := by
  rw [← Arm.partial_iff hx,splitAt,priority_false,priority_true,sub_pos,and_comm]

theorem Construction.tight (hg : C.arm.good) (hz : C.D.index C.D₀ = 0)
    (hx : simplex x) (hs : splitAt q x C.D₀) : C.D.Tight 0 (z q x) := by
  obtain ⟨hl,hu⟩ := (split_iff hx).mp hs
  intro i a ha
  apply hg.standard.slack
  rw [← hz]
  cases a
  · apply (hg.standard.passive ..).mpr
    apply hg.standard.2.2.2
    exact le_of_not_gt fun h => (Arm.pos_passive ha).not_ge ((hx.through_le h).trans hl.le)
  apply hg.standard.active
  apply hg.standard.2.2.2
  exact le_of_not_gt fun h => (Arm.pos_active hx ha).not_ge (hu.le.trans (hx.through_le h))

theorem Construction.basic.mean (hb : C.basic Q) (hx : simplex x) (ht : C.D.Tight 0 (z q x)) :
    C.D.fluid q x = Q.forward x := by
  rw [← Q.clone_mean q]
  ext j
  rw [Arm.fluid_apply,Arm.fluid_apply]
  refine sum_congr rfl fun i _ => sum_congr rfl fun a _ => ?_
  rcases (priority_pos hx q i a).eq_or_lt with he|he
  · rw [← he,zero_mul,zero_mul]
  exact congrArg _ (hb i a (ht _ _ he) j)

theorem Construction.basic.row (hb : C.basic Q) (hm : ValidCounts b m)
    (ht : C.D.Tight 0 (z b.alpha (proportions b m))) (y) :
    C.D.countStep m (wCounts b m) y = Q.clone.countStep m (wCounts b m) y := by
  rw [hm.fraction_eq] at ht
  refine sum_congr rfl fun z _ => ?_
  have hh : C.D.drawWeight z = Q.clone.drawWeight z := by
    refine prod_congr rfl fun i _ => prod_congr rfl fun u _ => prod_congr rfl fun k _ => ?_
    exact hb i u (ht i u (div_pos (Nat.cast_pos.mpr (Nat.zero_le _ |>.trans_lt k.isLt)) b.N_real)) _
  rw [hh]

theorem FinChain.clone_count (Q : FinChain (State d)) (he : b.N = b'.N)
    (hm : ValidCounts b m) (y) :
    Q.clone.countStep m (wCounts b m) y = Q.clone.countStep m (wCounts b' m) y := by
  cases b with | mk n k hk hk' =>
  cases b' with | mk n' k' hu hu' =>
  change n = n' at he
  subst n'
  obtain ⟨x,hx⟩ := hm.lift
  let x' : Pop d ⟨n,k',hu,hu'⟩ := x
  have ht : counts x' = m := hx
  conv_lhs => rw [← hx,← wip_counts,← Arm.count_image]
  conv_rhs => rw [← ht,← wip_counts,← Arm.count_image]
  rfl

theorem Construction.basic.count (hb : C.basic Q) (he : b.N = b'.N)
    (hm : ValidCounts b m) (ht : C.D.Tight 0 (z b.alpha (proportions b m)))
    (ht' : C.D.Tight 0 (z b'.alpha (proportions b m))) (y) :
    C.D.countStep m (wCounts b m) y = C.D.countStep m (wCounts b' m) y := by
  have hm' : ValidCounts b' m := Eq.trans hm he
  have he' : proportions b m = proportions b' m := by simp [proportions,he]
  rw [he'] at ht'
  rw [hb.row hm ht,hb.row hm' ht',Q.clone_count he hm]

end Competing
