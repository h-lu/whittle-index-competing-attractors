module
public import Solutions.Reduction.Quotas

/-! One rational midpoint for the two decisions, with all starts and all
full schedules quantified after the reduction. The exact multiples case
uses the equality of accumulation sets instead of a density assumption. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter Topology
namespace Competing
open Alg Candidate

def Segment.mid (I : Segment) := (I.left + I.right) / 2

theorem Segment.nontrivial.mid {I : Segment} (h : I.nontrivial) :
    (I.mid:ℝ) ∈ I.inside := by
  have he : (I.left:ℝ) < I.right := by exact_mod_cast h.2.1
  simp only [Segment.mid,Segment.inside,Set.mem_Ioo,Rat.cast_div,Rat.cast_ofNat,Rat.cast_add]
  constructor <;> linarith

def midcode (p : QCode × QCode) := nameQ ((readQ p.1 + readQ p.2)/2)
theorem midcode_prim : Primrec midcode := by
  have p := PR.input (id : QCode × QCode → _)
  exact ((p.fst.qread.add p.snd.qread).div (.const 2)).qname.direct

theorem along.eventually_closed {I : Segment} {q : ℝ} {B : Sizes}
    (h : along B q) (hq : q ∈ I.inside) :
    ∀ᶠ n in atTop, (B n).alpha ∈ I.closed :=
  (h.2.eventually (Ioo_mem_nhds hq.1 hq.2)).mono fun _ hm => I.inside_closed hm

namespace Reduction
variable {d : ℕ} {C : Construction d}

theorem use_interval (h : spectrum C) :
    ∃ make : Program → QCode, Computable make ∧
      ∀ P a, computes P a → unitSequence a →
        C.I.valid (make P) ∧
        ∀ B, (B = multiples (readQ (make P)) ∨ full B) →
          along B (readQ (make P)) → ∀ ι, acc (gapSeq C.D ι B) = targetInterval a := by
  obtain ⟨_,_,hI,_,hA,_,⟨g,hg,hg'⟩,_⟩ := h
  refine ⟨_,midcode_prim.to_comp.comp hg,fun P a ha hu => ?_⟩
  obtain ⟨I,hi,hsub,he,hg⟩ := hg' P a ha hu
  have hm : midcode (g P) = nameQ I.mid := by simp [he,midcode,Segment.code,Segment.mid]
  rw [hm]
  have hin := hsub (I.inside_closed hi.mid)
  refine ⟨by simpa [Segment.valid] using hin,?_⟩
  simp only [read_name]
  intro B hb hB ι
  rcases hb with rfl|hf
  · obtain ⟨B,hf,hB⟩ := full_schedule (hI.inside01 hin)
    exact (((hA ι I.mid hin).2 B hf hB).symm.trans
      (hg B hf (hB.eventually_closed hi.mid) ι))
  exact hg B hf (hB.eventually_closed hi.mid) ι

theorem common (h : spectrum C) : commonReduction C := by
  intro p hp
  obtain ⟨g,hg,hg'⟩ := use_interval h
  obtain ⟨F,a,hF,ha⟩ := signalseq hp
  refine ⟨_,hg.comp hF,fun e => ?_⟩
  obtain ⟨hc,hu,hy,hn⟩ := ha e
  obtain ⟨hv,hb⟩ := hg' _ _ hc hu
  refine ⟨hv,fun B hB hal ι => ?_⟩
  have he := hb B hB hal ι
  have hD := h.1.standard
  have hq := h.2.2.1.inside01 hv.2
  have ht := Arm.hard_tendsto hD.1 hD.2.1 (Set.Ioo_subset_Icc_self hq) hal
    (fun n => ι (B n))
  by_cases H : p e
  · have hz := Arm.acc_single hD.1 (he.trans (hy H))
    refine ⟨iff_of_true H hz,iff_of_true H ⟨C.D.relaxed (readQ (g (F e))) - 0,?_⟩,fun h => (h H).elim⟩
    have ht' := ht.sub hz
    simp only [gapSeq,Arm.gap,sub_sub_cancel] at ht'
    exact ht'
  obtain ⟨c,hc,hc'⟩ := hn H
  have hs := Arm.acc_split hD.1 hc (he.trans hc')
  have hnot (v : ℝ) (hv : Tendsto (gapSeq C.D ι B) atTop (𝓝 v)) : False :=
    hs.2.ne ((hs.1.symm.trans hv.liminf_eq).trans hv.limsup_eq.symm)
  exact ⟨iff_of_false H (hnot _),iff_of_false H
    (fun ⟨v,hv⟩ => hnot _ (ht.sub hv)),fun _ => hs⟩

end Reduction
end Competing
