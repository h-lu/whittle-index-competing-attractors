module
public import Solutions.Spectrum.Compile
public import Solutions.Reduction.Realize

/-! From the actual uniform stationary gap formula on regular compact sets
to the complete interval claims, including schedules without a limiting quota. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter Topology
namespace Competing
open Candidate
namespace Spectrum
variable {d : ℕ} {C : Construction d} {e : ℕ} {B : Sizes} {S : Set ℝ}

theorem profile_fields (h : profileLaw C) :
    MonotoneOn C.profile unit ∧ Set.MapsTo C.profile unit unit ∧
    ContinuousOn C.profile unit ∧ effectiveScalar U C.profile := by
  have hx : U.closed = unit := closed_U
  rw [← hx]
  exact ⟨h.1.monotoneOn,h.2.1.mapsTo,h.2.2.1,h.2.2.2.1⟩

theorem row_computable {g : ℕ → ℕ → ℚ}
    (h : Computable (fun p : ℕ × ℕ => nameQ (g p.1 p.2))) (e : ℕ) :
    Computable (nameQ ∘ g e) := by
  exact (h.comp ((Computable.const e).pair Computable.id)).of_eq (fun _ => rfl)

theorem tape_set (h : profileLaw C) (e : ℕ) :
    let S := C.profile '' targetInterval (Tape.h e)
    (∃ a b, 0 ≤ a ∧ a ≤ b ∧ b ≤ 1 ∧ S = Set.Icc a b) ∧
      ∃ a, unitSequence a ∧ Computable (nameQ ∘ a) ∧ targetInterval a = S := by
  obtain ⟨hm,hb,hc,he⟩ := profile_fields h
  exact map_interval (Tape.h_bounds e).1
    (row_computable Tape.computable_h e) hm hc hb he

theorem formula_image (h : transferFormula C) (hp : profileLaw C) (hs : IsCompact S)
    (hj : S ⊆ C.J.closed) (he : ∀ x ∈ S, sameCell e (C.ξ x))
    (hb : throughStages B) (hi : ∀ᶠ n in atTop, (B n).alpha ∈ S)
    (ι : Starts d) :
    acc (gapSeq C.D ι B) = C.profile '' targetInterval (Tape.h e) := by
  let u := values (Tape.h e)
  let v := C.profile ∘ u
  have hv : Tendsto (fun n => dist (gapSeq C.D ι B n) (v (stage (B n).N))) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.2
    intro ε hε
    obtain ⟨L,hL⟩ := h S hs (fun x hx => ⟨hj hx,(he x hx).1⟩) _ (half_pos hε)
    have hN : Tendsto (fun n => (B n).N) atTop atTop := by
      refine tendsto_atTop.2 fun k => ?_
      by_contra hn
      have hf := not_eventually.mp hn
      let M := ∑ i ∈ Finset.range k, stage i
      obtain ⟨n,hn,hn'⟩ := (hf.and_eventually (hb.1.eventually (eventually_gt_atTop M))).exists
      exact hn'.not_ge (Finset.single_le_sum (f := stage) (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.mpr (lt_of_not_ge hn)))
    filter_upwards [hi,hN.eventually (eventually_ge_atTop L)] with n hn hn'
    have ha := hL (B n) hn' hn (ι (B n))
    dsimp only [Construction.predicted] at ha
    rw [(he _ hn).2] at ha
    rw [Real.dist_eq,sub_zero,abs_of_nonneg dist_nonneg,Real.dist_eq]
    exact ha.trans_lt (half_lt_self hε)
  have hu := within_values (Tape.h_bounds e).1
  refine (acc_close hv).trans ((hb.acc_eq v).trans ?_)
  have hm := hu.acc_map (profile_fields hp).2.2.1
  exact hm.trans (congrArg (Set.image C.profile) ((Solution.proves_queueLaw.2 e).2.2.1))

theorem regular_image (h : transferFormula C) (hp : profileLaw C)
    {q : ℚ} (hq : (q:ℝ) ∈ C.J.inside) :
    ∃ e, ∀ B, throughStages B → along B q → ∀ ι,
      acc (gapSeq C.D ι B) = C.profile '' targetInterval (Tape.h e) := by
  obtain ⟨e,he⟩ := C.regular_near q
  have hn : ∀ᶠ x in 𝓝 (q:ℝ), x ∈ C.J.closed ∧ sameCell e (C.ξ x) :=
    Eventually.and (Icc_mem_nhds hq.1 hq.2 : ∀ᶠ x in 𝓝 (q:ℝ), x ∈ C.J.closed) he
  obtain ⟨l,r,_,hm,hs⟩ := exists_Icc_mem_subset_of_mem_nhds hn
  exact ⟨e,fun B hb ha ι => formula_image h hp (S := Set.Icc l r) isCompact_Icc
    (fun _ hx => (hs hx).1) (fun _ hx => (hs hx).2) hb (ha.2.eventually hm) ι⟩

theorem each (h : transferFormula C) (hp : profileLaw C) (hl : localStructure C) :
    intervalAtEach C := by
  intro ι q hq
  obtain ⟨e,he⟩ := regular_image h hp (hl.2.1 hq)
  have hq' := hl.1.rat hq
  have hm := he _ (multiples_through hq') (along_multiples hq') ι
  obtain ⟨a,b,h1,h2,h3,hs⟩ := (tape_set hp e).1
  exact ⟨⟨a,b,h1,h2,h3,hm.trans hs⟩,fun B hf ht => (he B hf.through ht ι).trans hm.symm⟩

theorem effective (h : transferFormula C) (hp : profileLaw C)
    (hl : localStructure C) (hj : C.J.nontrivial) : effectiveIntervals C := by
  obtain ⟨M,hM,hm⟩ := compiled hj hl.1 hl.2.2.1 hp
  refine ⟨M,hM,fun p a ha hu => ?_⟩
  obtain ⟨e,I,hn,hs,he,hc,ht⟩ := hm p a ha hu
  exact ⟨I,hn,hs,he,fun B hf hb ι =>
    (formula_image h hp (S := I.closed) isCompact_Icc
      (fun _ hx => C.J.inside_closed (hl.2.1 (hs hx))) hc hf.through hb ι).trans ht⟩

theorem exact_family (h : transferFormula C) (hp : profileLaw C)
    (hl : localStructure C) (hj : C.J.nontrivial) : exactlyIntervals C := by
  intro ι S
  constructor
  · rintro ⟨q,hq,rfl⟩
    obtain ⟨e,he⟩ := regular_image h hp (hl.2.1 hq)
    have hm := he _ (multiples_through (hl.1.rat hq)) (along_multiples (hl.1.rat hq)) ι
    obtain ⟨a,ha,hg,he⟩ := (tape_set hp e).2
    exact ⟨a,ha,hg,he.trans hm.symm⟩
  rintro ⟨a,hu,ha,rfl⟩
  obtain ⟨p,hp'⟩ := Computable_program ha
  obtain ⟨_,_,hm⟩ := effective h hp hl hj
  obtain ⟨I,hn,hs,_,he⟩ := hm p a hp' hu
  have hq := hs (I.inside_closed hn.mid)
  obtain ⟨B,hf,hB⟩ := full_schedule (hl.1.inside01 hq)
  exact ⟨I.mid,hq,(((each h hp hl) ι _ hq).2 B hf hB).symm.trans
    (he B hf (hB.eventually_closed hn.mid) ι)⟩

end Spectrum
end Competing
