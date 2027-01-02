module
public import Solutions.Selection.Small

/-! A closed subset avoiding the minimizing orbits is exponentially
unlikely under WIP. Only the limiting quota has to be in the domain. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter Topology Finset
open scoped Classical
namespace Competing
variable {d : ℕ} {A : RationalArm d} {D : Arm d} {q c : ℝ} {B : Sizes}

theorem Arm.rate_nonneg (h : D.finiteChain q) (hD : D.Stochastic) (hP : D.positive)
    {x} (hx : simplex x) : 0 ≤ D.rate q x := by
  obtain ⟨F,hF,_⟩ := (h.min_zero hD hP hx).1
  obtain ⟨E,hE,he⟩ := rate_min h hD ⟨_,hF⟩ x
  exact he.symm ▸ add_nonneg (u_nonneg h hD hE) (between_nonneg hD hP ..)

namespace RationalArm.good
variable (h : A.good) (hq : inDomain A.real q)
include h hq

theorem rate_continuous : ContinuousOn (A.real.rate q) {x | simplex x} := by
  obtain ⟨R,hR,hr⟩ := hq
  let p : Alg.Rated := ⟨⟨d,A,h⟩,R,hR⟩
  exact p.continuous.comp (f := fun x => (q,x)) (continuousOn_const.prodMk continuousOn_id)
    fun _ hx => ⟨hr,hx⟩

theorem error (hB : along B q) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ ι m, ValidCounts (B n) m → gridError A.real q (B n) ι m ≤ ε := by
  obtain ⟨R,hR,hr⟩ := hq
  let p : Alg.Rated := ⟨⟨d,A,h⟩,R,hR⟩
  exact p.along_error hr hB he

theorem away {S : Set (V d)} (hs : IsClosed S)
    (h0 : ∀ x ∈ S, simplex x → A.real.rate q x ≠ 0) :
    ∃ a : ℝ, 0 < a ∧ ∀ x ∈ S, simplex x → a ≤ A.real.rate q x := by
  let T := {x | simplex x} ∩ S
  by_cases ht : T.Nonempty
  · have hc := (simplex_compact d).inter_right hs
    obtain ⟨x,⟨hx,hx'⟩,hm⟩ := hc.exists_isMinOn ht ((h.rate_continuous hq).mono Set.inter_subset_left)
    exact ⟨_,lt_of_le_of_ne (Arm.rate_nonneg hq.finite h.1 h.pos hx) (h0 x hx' hx).symm,
      fun _ hy hz => hm ⟨hz,hy⟩⟩
  exact ⟨1,one_pos,fun x hx hx' => (ht ⟨x,hx',hx⟩).elim⟩

theorem exclude (hB : along B q) (ι : (n : ℕ) → Initial d (B n))
    {S : Set (V d)} (hs : IsClosed S) (h0 : ∀ x ∈ S, simplex x → A.real.rate q x ≠ 0)
    {f : ℕ → V d → ℝ} {C : ℝ} (hc : 0 ≤ C)
    (hf : ∀ᶠ n in atTop, ∀ x, simplex x → f n x ≤ C ∧ (x ∉ S → f n x ≤ 0)) :
    expSmall B (fun n => A.real.mean (ι n) (f n)) := by
  obtain ⟨a,ha,hv⟩ := h.away hq hs h0
  apply (((expSmall.decay B (half_pos ha)).scale hB hc).card hB d).mono
  filter_upwards [h.error hq hB (half_pos ha),hf] with n hn hh
  have hu (i : Cell d (B n)) :
      A.real.massAt (ι n) i * f n (Cell.pt i) ≤ C * (B n).decay (a/2) := by
    have hp : 0 < A.real.massAt (ι n) i := h.atom_pos i.valid (ι n)
    have hl := hh _ i.simplex
    by_cases hi : Cell.pt i ∈ S
    · have he : |Arm.negLog (B n) (A.real.massAt (ι n) i) - A.real.rate q (Cell.pt i)| ≤ a/2 :=
        hn _ _ i.valid
      have hm : A.real.massAt (ι n) i ≤ (B n).decay (a/2) :=
        (Arm.decay_log hp (B n)).symm.trans_le ((B n).decay_anti.antitone
          (by linarith [abs_le.mp he,hv _ hi i.simplex]))
      rw [mul_comm]
      exact mul_le_mul hl.1 hm hp.le hc
    exact (mul_nonpos_of_nonneg_of_nonpos hp.le (hl.2 hi)).trans
      (mul_nonneg hc ((B n).decay_pos _).le)
  exact (sum_le_sum (s := univ) fun i _ => hu i).trans_eq (by simp)

theorem mean_upper (hB : along B q) (ι : (n : ℕ) → Initial d (B n))
    {f : V d → ℝ} (hf : Continuous f)
    (h0 : ∀ x, simplex x → A.real.rate q x = 0 → f x < c) :
    ∀ᶠ n in atTop, A.real.mean (ι n) f < c := by
  let T := {x | simplex x ∧ A.real.rate q x = 0}
  have ht : IsCompact T := by
    apply Set.Finite.isCompact
    refine Set.Finite.subset hq.finite ?_
    rintro x ⟨hx,hz⟩
    obtain ⟨E,hE,he⟩ := (Arm.rate_zero hq.finite h.1 h.pos hx).mp hz
    exact (hE.1.periodic h.1 he).chain h.1
  have hn : T.Nonempty := by
    have hp := (h.equilibrium_spec hq.inside).orbit
    obtain ⟨E,hE⟩ := Arm.minimizing_exists hq.finite h.1 ⟨_,hp⟩
    obtain ⟨x,hx⟩ := hE.1.nonempty
    exact ⟨x,hE.1.simplex h.1 hx,(hE.1.rate_eq hq.finite h.1 h.pos hx).trans hE.2⟩
  obtain ⟨x,⟨hx,hx'⟩,hm⟩ := ht.exists_isMaxOn hn hf.continuousOn
  obtain ⟨v,hv,hv'⟩ := exists_between (h0 x hx hx')
  obtain ⟨C,hc⟩ := (simplex_compact d).exists_bound_of_continuousOn
    (hf.sub (continuous_const (y := v))).continuousOn
  have he : expSmall B (fun n => A.real.mean (ι n) (fun x => f x-v)) := by
    refine h.exclude hq hB ι (isClosed_le (continuous_const (y := v)) hf) ?_
      (le_max_right C 0) (.of_forall fun y z hz => ?_)
    · intro y hy hy' hzero
      exact hv.not_ge (le_trans hy (hm (show y ∈ T from ⟨hy',hzero⟩)))
    · exact ⟨(le_abs_self _).trans (by simpa only [Real.norm_eq_abs,Pi.sub_apply] using (hc z hz).trans (le_max_left C 0)),fun h' => sub_nonpos.mpr (le_of_not_ge h')⟩
  obtain ⟨a,ha,he'⟩ := he.get
  filter_upwards [he',(hB.decay ha).eventually (gt_mem_nhds (sub_pos.mpr hv'))] with n hn' ht'
  rw [← Arm.mean_sub,Arm.mean_const h.1] at hn'
  exact sub_lt_sub_iff_right v |>.mp (hn'.trans_lt ht')

end RationalArm.good
end Competing
