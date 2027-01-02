module
public import Solutions.Reduction.Signal
public import Solutions.Theorem2_1

/-! Exact multiples, full schedules and bounds on actual gaps. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter Topology Finset
namespace Competing

variable {q : ℚ} {a : ℝ} {I : Segment}

theorem Segment.nontrivial.inside01 (h : I.nontrivial) (ha : a ∈ I.closed) :
    a ∈ Set.Ioo (0:ℝ) 1 :=
  ⟨lt_of_lt_of_le (by exact_mod_cast h.1) ha.1,
    lt_of_le_of_lt ha.2 (by exact_mod_cast h.2.2)⟩

theorem Segment.nontrivial.rat (h : I.nontrivial) (ha : (q:ℝ) ∈ I.closed) :
    q ∈ Set.Ioo (0:ℚ) 1 :=
  ⟨by exact_mod_cast (h.inside01 ha).1, by exact_mod_cast (h.inside01 ha).2⟩

theorem Segment.inside_closed (I : Segment) : I.inside ⊆ I.closed :=
  Set.Ioo_subset_Icc_self

theorem multiples_exact (hq : q ∈ Set.Ioo (0:ℚ) 1) (n : ℕ) :
    (multiples q n).N = (n+1)*q.den ∧ (multiples q n).alpha = q := by
  have hp := Rat.num_pos.mpr hq.1
  have hd := q.den_pos
  have he : (q.num.toNat:ℚ)/q.den = q := by
    rw [← Int.cast_natCast (R := ℚ),Int.toNat_of_nonneg hp.le,Rat.num_div_den]
  have hk : 0 < q.num.toNat := by omega
  have hm : q.num.toNat < q.den := by
    have hm := (div_lt_one (show (0:ℚ) < q.den by positivity)).mp (he.trans_lt hq.2)
    exact_mod_cast hm
  have hb : 0 < (n+1)*q.num.toNat ∧ (n+1)*q.num.toNat < (n+1)*q.den :=
    ⟨by positivity,Nat.mul_lt_mul_of_pos_left hm (by omega)⟩
  unfold multiples budget
  rw [dite_eq_left hb]
  refine ⟨rfl,?_⟩
  change (↑((n+1)*q.num.toNat):ℝ) / ↑((n+1)*q.den) = q
  rw [Nat.cast_mul,Nat.cast_mul,mul_div_mul_left _ _ (by positivity : ((n+1:ℕ):ℝ) ≠ 0)]
  simpa using congrArg (fun v : ℚ => (v:ℝ)) he

theorem along_multiples (hq : q ∈ Set.Ioo (0:ℚ) 1) : along (multiples q) q := by
  refine ⟨tendsto_atTop.2 fun k => ?_,
    tendsto_const_nhds.congr (fun n => (multiples_exact hq n).2.symm)⟩
  filter_upwards [eventually_ge_atTop k] with n hn
  rw [(multiples_exact hq _).1]
  exact (hn.trans (Nat.le_succ _)).trans (Nat.le_mul_of_pos_right _ q.den_pos)

theorem full_schedule (ha : a ∈ Set.Ioo (0:ℝ) 1) : ∃ B, full B ∧ along B a := by
  let B : Sizes := fun n => budget n ⌊a*n⌋₊
  have e : ∀ᶠ n in atTop, (B n).N = n ∧ |(B n).alpha - a| ≤ 1/n := by
    have hlarge : Tendsto (fun n : ℕ => a*n) atTop atTop :=
      tendsto_natCast_atTop_atTop.const_mul_atTop ha.1
    filter_upwards [eventually_gt_atTop 0,hlarge.eventually (eventually_ge_atTop 1)]
      with n hn hh
    have hp : 0 < (n:ℝ) := by positivity
    have hf := Nat.floor_le (mul_nonneg ha.1.le hp.le)
    have ht : ⌊a*n⌋₊ < n := by exact_mod_cast hf.trans_lt (mul_lt_of_lt_one_left hp ha.2)
    dsimp only [B,budget]
    rw [dite_eq_left (And.intro (Nat.floor_pos.mpr hh) ht)]
    refine ⟨rfl,?_⟩
    change |(⌊a*n⌋₊:ℝ) / n - a| ≤ 1/n
    rw [abs_of_nonpos (sub_nonpos.mpr ((div_le_iff₀ hp).mpr hf)),neg_sub,sub_div' hp.ne',
      div_le_div_iff_of_pos_right hp]
    linarith [Nat.lt_floor_add_one (a*n)]
  have ht : full B := e.mono fun _ h => h.1
  refine ⟨B,ht,tendsto_id.congr' (ht.mono fun _ h => h.symm),?_⟩
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  filter_upwards [e,((tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop 1).eventually
    (gt_mem_nhds hε)] with n hn he
  rw [Real.dist_eq]
  exact hn.2.trans_lt he

variable {d : ℕ} {D : Arm d} {B : Sizes}

theorem Arm.uniform_pay (D : Arm d) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ b : Budget, ∀ x : Pop d b, ∀ a, |D.reward x a| ≤ c := by
  let c := ∑ i, ∑ a, |D.r a i|
  have h (i : State d) (a : Bool) : |D.r a i| ≤ c :=
    (single_le_sum (f := fun a => |D.r a i|) (fun _ _ => abs_nonneg _) (mem_univ a)).trans
    (single_le_sum (f := fun i => ∑ a, |D.r a i|) (fun _ _ => by positivity) (mem_univ i))
  refine ⟨c,by unfold c; positivity,fun b x a => ?_⟩
  rw [Arm.reward,abs_div,Nat.abs_cast,div_le_iff₀ b.N_real]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun l _ => h (x l) (act a l))).trans ?_)
  simp [mul_comm]

theorem Arm.gapSeq_bounds (hD : D.Stochastic) (ι : Starts d) (B : Sizes) :
    IsBoundedUnder (· ≥ ·) atTop (gapSeq D ι B) ∧
    IsBoundedUnder (· ≤ ·) atTop (gapSeq D ι B) := by
  obtain ⟨c,hc,h⟩ := D.uniform_pay
  have h' (b : Budget) (σ : Policy d b) : |D.upper σ (ι b)| ≤ c := by
    have ha := fun n => abs_le.mp (Arm.cesaro_bound hD σ (ι b) hc (h b) n)
    obtain ⟨h1,h2⟩ := Arm.cesaro_bounded hD σ (ι b)
    exact abs_le.mpr ⟨(le_liminf_of_le h1.isCoboundedUnder_ge
      (.of_forall fun n => (ha n).1)).trans (liminf_le_limsup h1 h2),
      limsup_le_of_le h2.isCoboundedUnder_le (.of_forall fun n => (ha n).2)⟩
  refine ⟨isBoundedUnder_of_eventually_ge (a := 0)
    (.of_forall fun n => (Arm.gap_bounds hD _ (ι (B n))).2.1),
    isBoundedUnder_of_eventually_le (a := c - -c) (.of_forall fun n => ?_)⟩
  have : Nonempty (Policy d (B n)) := ⟨wip⟩
  exact sub_le_sub (ciSup_le fun σ => (abs_le.mp (h' (B n) σ)).2)
    (abs_le.mp (h' (B n) wip)).1

theorem Arm.acc_single (hD : D.Stochastic) {ι : Starts d}
    (he : acc (gapSeq D ι B) = {a}) : Tendsto (gapSeq D ι B) atTop (𝓝 a) := by
  obtain ⟨hl,hu⟩ := gapSeq_bounds hD ι B
  have h₁ := mem_acc_iff.mpr (MapClusterPt.liminf hu.isCoboundedUnder_ge hl)
  have h₂ := mem_acc_iff.mpr (MapClusterPt.limsup hl.isCoboundedUnder_le hu)
  rw [he,Set.mem_singleton_iff] at h₁ h₂
  exact tendsto_of_liminf_eq_limsup h₁ h₂ hu hl

theorem Arm.acc_split (hD : D.Stochastic) {ι : Starts d} (ha : 0 < a)
    (he : acc (gapSeq D ι B) = Set.Icc 0 a) :
    liminf (gapSeq D ι B) atTop = 0 ∧ 0 < limsup (gapSeq D ι B) atTop := by
  obtain ⟨hl,hu⟩ := gapSeq_bounds hD ι B
  have hm := mem_acc_iff.mpr (MapClusterPt.liminf hu.isCoboundedUnder_ge hl)
  have h₀ : 0 ∈ acc (gapSeq D ι B) := he ▸ Set.left_mem_Icc.mpr ha.le
  have h₁ : a ∈ acc (gapSeq D ι B) := he ▸ Set.right_mem_Icc.mpr ha.le
  rw [he] at hm
  exact ⟨le_antisymm ((mem_acc_iff.mp h₀).liminf_le hl) hm.1,
    ha.trans_le ((mem_acc_iff.mp h₁).le_limsup hu)⟩

end Competing
