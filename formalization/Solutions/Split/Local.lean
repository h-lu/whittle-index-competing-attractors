module
public import Solutions.Corollary3_7

/-! At a strict split all actions available to priority in the same
split cell are tight at the limiting supporting price. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter Topology Finset
open scoped Classical
namespace Competing
open Support
variable {d : ℕ} {A : RationalArm d} {D : Arm d} {q α ν : ℝ} {B : Sizes}
  {p x : V d} {i : State d}

theorem splitAt.prefix (h : splitAt q p i) (hp : simplex p) :
    before p i < q ∧ q < through p i :=
  (Arm.partial_iff hp).mp ⟨h.2,sub_pos.mp h.1⟩

theorem splitAt.transfer (hp : Arm.Fixed D q p) (hD : D.Standard)
    (h : splitAt q p i) (hx : simplex x) (h' : splitAt α x i)
    (j) (a) (hv : 0 < z α x j a) : 0 < z q p j a := by
  obtain ⟨hl,hu⟩ := h.prefix hp.simplex
  obtain ⟨hl',hu'⟩ := h'.prefix hx
  have hj := hp.pos hD.1 hD.2.1 j
  rcases lt_trichotomy j i with hji | rfl | hij
  · have hb := Arm.full_of_le ((hp.simplex.through_le hji).trans hl.le)
    cases a
    · simp [z,Arm.full_of_le ((hx.through_le hji).trans hl'.le)] at hv
    · simpa [z,hb]
  · cases a
    · exact h.1
    · exact h.2
  · have hb := Arm.empty_of_le hp.simplex (hu.le.trans (hp.simplex.through_le hij))
    cases a
    · simpa [z,hb]
    · simp [z,Arm.empty_of_le hx (hu'.le.trans (hx.through_le hij))] at hv

theorem splitAt.tube (h : splitAt q p i) (hB : along B q) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ n in atTop, ∀ x, tv x p < r → splitAt (B n).alpha x i := by
  let L := (d+2:ℝ)
  have hL : 0 < L := by unfold L; positivity
  let r := min (z q p i false) (z q p i true)/(4*L)
  have hr : 0 < r := div_pos (lt_min h.1 h.2) (by positivity)
  refine ⟨r,hr,?_⟩
  filter_upwards [Metric.tendsto_nhds.mp hB.2 r hr] with n hn
  rw [Real.dist_eq] at hn
  intro x hx
  have he : 4*L*r = min (z q p i false) (z q p i true) := mul_div_cancel₀ _ (by positivity)
  have hall (a) : 0 < z (B n).alpha x i a := by
    have ha : min (z q p i false) (z q p i true) ≤ z q p i a := by
      cases a
      · exact min_le_left ..
      · exact min_le_right ..
    have hu := (priority_diff (B n).alpha q x p i a).trans_lt
      (mul_lt_mul_of_pos_left (show |(B n).alpha-q| + ‖x-p‖ < 4*r by
        linarith [tv_norm x p]) hL)
    linarith [abs_lt.mp hu]
  exact ⟨hall _,hall _⟩

namespace Arm
theorem Tight.zero (ht : D.Tight ν (z α x)) (hx : simplex x) : D.residualAt α ν x = 0 := by
  apply sum_eq_zero
  intro j _
  apply sum_eq_zero
  intro a _
  rcases (priority_pos hx α j a).eq_or_lt with h | h
  · exact mul_eq_zero.mpr (Or.inl h.symm)
  exact mul_eq_zero.mpr (Or.inr (ht j a h))

theorem Fixed.tube (hp : D.Fixed q p) (hD : D.Standard)
    (hi : splitAt q p i) (hB : along B q)
    (hν : D.relaxed q = (D.gh ν).1 + ν*q) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ n in atTop, ∀ x, Competing.simplex x → tv x p < r →
      D.residualAt (B n).alpha ν x = 0 := by
  obtain ⟨r,hr,ht⟩ := hi.tube hB
  refine ⟨r,hr,ht.mono fun n hn x hx he => ?_⟩
  exact Tight.zero (fun j a hv => (hp.optimum hD).tight hD hν j a
    (hi.transfer hp hD hx (hn x he) j a hv)) hx

theorem residual_upper (hD : D.Standard) (ν : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ α x, simplex x → D.residualAt α ν x ≤ C := by
  obtain ⟨l,C,_,hp,hh⟩ := slack_range hD.1 hD.2.1 ν
  refine ⟨C,hp,fun α x hx => ?_⟩
  have hu (i a) : D.slack ν i a ≤ C := (hh i a).elim (fun h => h.trans_le hp.le) fun h => h.2
  exact (sum_le_sum (s := univ) fun i _ => sum_le_sum (s := univ) fun a _ =>
    mul_le_mul_of_nonneg_left (hu i a) (priority_pos hx α i a)).trans_eq
    (by simp only [← sum_mul,priority_total hx α,one_mul])

theorem residual_continuous (D : Arm d) (ν : ℝ) :
    Continuous (fun t : ℝ × V d => D.residualAt t.1 ν t.2) := by
  unfold residualAt
  apply continuous_finsetSum
  intro i _
  apply continuous_finsetSum
  intro a _
  cases a <;> simp only [z,allocation,Bool.false_eq_true,↓reduceIte] <;> fun_prop

end Arm

theorem RationalArm.good.sole_exp (h : A.good) (hq : inDomain A.real q)
    (hp : A.real.Fixed q p) (hi : splitAt q p i) (hB : along B q)
    (ι : (n : ℕ) → Initial d (B n)) (hs : A.real.sole q p) :
    expSmall B (fun n => A.real.gap (B n) (ι n)) := by
  obtain ⟨ν,hν⟩ := h.price hq.inside
  obtain ⟨r,hr,ht⟩ := hp.tube h.standard hi hB hν
  obtain ⟨C,hc,hu⟩ := Arm.residual_upper h.standard ν
  have he : expSmall B (fun n => A.real.mean (ι n) (A.real.residualAt (B n).alpha ν)) := by
    refine h.exclude hq hB ι (S := {x | r ≤ tv x p}) ?_ ?_ hc.le ?_
    · exact isClosed_le continuous_const (show Continuous (fun x => tv x p) by unfold tv; fun_prop)
    · intro x hx hx' hz
      obtain ⟨E,hE,hxE⟩ := (Arm.rate_zero hq.finite h.1 h.pos hx').mp hz
      rw [hs.only hp hq.finite h.1 hE,mem_singleton] at hxE
      exact hr.not_ge ((show r ≤ tv x p from hx).trans_eq (by rw [hxE,tv_self]))
    · exact ht.mono fun n hn x hx => ⟨hu _ _ hx, fun he => (hn x hx (lt_of_not_ge he)).le⟩
  refine he.mono (.of_forall fun n => ?_)
  rw [Arm.mean_residual h.1,Arm.gap]
  have hb := (Arm.gap_bounds h.1 _ (ι n)).1
  unfold Arm.lossOpt at hb
  linarith [Arm.dual_bound h.1 h.standard.2.1
    (show (B n).alpha ∈ Set.Icc (0:ℝ) 1 from ⟨(B n).alpha_pos.le,(B n).alpha_lt.le⟩) ν]

end Competing
