module
public import Solutions.Queue.Service
public import Solutions.Queue.Simulation

/-! Construction 4.1, including finite emission and index zero. -/
@[expose] public section
set_option autoImplicit false
open Filter Topology
namespace Competing

theorem mem_acc_iff {x : ℝ} {u : ℕ → ℝ} :
    x ∈ acc u ↔ MapClusterPt x atTop u := by
  refine ⟨?_,fun h => h.tendsto_subseq⟩
  rintro ⟨ψ,hψ,h⟩
  exact mapClusterPt_iff_frequently.2 fun _ hs =>
    hψ.tendsto_atTop.frequently (h.eventually hs).frequently

theorem acc_interval {u : ℕ → ℝ}
    (hl : IsBoundedUnder (· ≥ ·) atTop u) (hu : IsBoundedUnder (· ≤ ·) atTop u)
    (h : ∀ ε > 0, ∀ᶠ n in atTop, u (n+1) - u n < ε) :
    acc u = Set.Icc (liminf u atTop) (limsup u atTop) := by
  ext x
  rw [mem_acc_iff,Set.mem_Icc]
  refine ⟨fun hx => ⟨hx.liminf_le hl,hx.le_limsup hu⟩,?_⟩
  rintro ⟨hx,hy⟩
  refine mapClusterPt_iff_frequently.2 ?_
  intro s hs
  obtain ⟨ε,hε,hsub⟩ := Metric.mem_nhds_iff.mp hs
  by_contra hf
  obtain ⟨m,hm⟩ := eventually_atTop.1 ((h ε hε).and (not_frequently.mp hf))
  have hstay (n : ℕ) (hn : m ≤ n) (hn' : u n < x+ε) : u n ≤ x-ε := by
    by_contra! hn''
    apply (hm n hn).2
    apply hsub
    rw [Metric.mem_ball,Real.dist_eq,abs_lt]
    constructor <;> linarith
  obtain ⟨k,hk,hk'⟩ := frequently_atTop.mp
    (frequently_lt_of_liminf_lt hu.isCoboundedUnder_ge
      (show liminf u atTop < x+ε by linarith)) m
  have bound (n : ℕ) (hn : k ≤ n) : u n ≤ x-ε := by
    induction n,hn using Nat.le_induction with
    | base => exact hstay _ hk hk'
    | succ n hn ih =>
      apply hstay _ (by omega)
      linarith [(hm n (by omega)).1]
  obtain ⟨n,hn,hn'⟩ := frequently_atTop.mp
    (frequently_lt_of_lt_limsup hl.isCoboundedUnder_le
      (show x-ε < limsup u atTop by linarith)) k
  exact hn'.not_ge (bound n hn)

theorem Solution.proves_queueLaw : Candidate.queueLaw := by
  refine ⟨Tape.computable_h, fun e => ?_⟩
  obtain ⟨hb,hs⟩ := Tape.h_bounds e
  refine ⟨hb,hs,?_,fun he _ ha => Tape.queue_interval ha he⟩
  refine acc_interval (isBoundedUnder_of_eventually_ge (a := 0)
    (Eventually.of_forall fun n => by exact_mod_cast (hb n).1))
    (isBoundedUnder_of_eventually_le (a := 1)
      (Eventually.of_forall fun n => by exact_mod_cast (hb n).2)) ?_
  intro ε hε
  filter_upwards [(tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually
    (gt_mem_nhds hε)] with n hn
  refine lt_of_le_of_lt ((le_abs_self _).trans ?_) hn
  have he := hs n
  unfold Tape.rate at he
  have h' := (Rat.cast_le (K := ℝ)).mpr he
  simpa using h'

end Competing
