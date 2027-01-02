module
public import Solutions.Reduction.Promise
public import Solutions.Reduction.Upper
public import Solutions.Theorem3_6
public import Solutions.Proposition3_1

/-! Transfer to the two promise interfaces and to the problem with
certified side information. The advice program actually runs discovery.
The upper tests need no decision procedure for advice correctness. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter Topology
namespace Competing
open Alg Candidate Construction
open scoped Classical
variable {d : ℕ} {C : Construction d}

theorem Candidate.spectrum.problems (h : spectrum C) (ι : Starts d) {B : Schedule}
    (hB : Reduction.named B) (hb : ∀ q : ℚ, (q:ℝ) ∈ C.I.closed →
      (B q = multiples q ∨ full (B q)) ∧ along (B q) q) : bothProblems C ι B := by
  obtain ⟨h₀,h₁⟩ := Reduction.membership h.1 ι hB
  refine ⟨⟨h₀,?_⟩,h₁,?_⟩
  · intro p hp
    obtain ⟨f,hf,he⟩ := Reduction.common h p hp
    refine ⟨f,hf,fun e => ⟨(he e).1,?_⟩⟩
    obtain ⟨ha,hb⟩ := hb _ (he e).1.2
    exact ((he e).2 _ ha hb ι).1
  intro p hp
  obtain ⟨f,hf,he⟩ := Reduction.common h p hp
  refine ⟨f,hf,fun e => ⟨(he e).1,?_⟩⟩
  obtain ⟨ha,hb⟩ := hb _ (he e).1.2
  exact ((he e).2 _ ha hb ι).2.1

theorem Candidate.spectrum.decide (h : spectrum C) : decisions C :=
  fun ι => ⟨h.problems ι Reduction.multiples_named
    (fun _ hq => ⟨Or.inl rfl,along_multiples (h.2.2.1.rat hq)⟩),
    fun _ hK => h.problems ι (Reduction.rule_named hK.1)
      (fun _ hq => ⟨Or.inr (hK.2 _ hq).1,(hK.2 _ hq).2⟩),Reduction.promise h ι⟩

def canonical (I : Segment) (x : QCode) : ℚ := if I.valid x then readQ x else I.left

theorem canonical_prim (I : Segment) : Primrec (canonical I) :=
  Primrec.ite I.valid_test Alg.read (Primrec.const _)

theorem Candidate.spectrum.give (h : spectrum C) :
    ∃ give : QCode → Advice, Computable give ∧
      ∀ x, C.I.valid x → C.certified (x,give x) := by
  obtain ⟨c,hc⟩ := Solution.proves_proposition3_1.2
  obtain ⟨approx,modulus,bound,hr⟩ := Solution.proves_theorem3_6
  have hn := h.2.2.1
  have hdom (x : QCode) : (Domain.point (canonical C.I x)).valid C.D := by
    have hi : (canonical C.I x:ℝ) ∈ C.I.closed := by
      unfold canonical
      split
      · exact (by assumption : C.I.valid x).2
      · exact ⟨le_rfl,by exact_mod_cast hn.2.1.le⟩
    obtain ⟨h₁,h₂⟩ := hn.rat hi
    exact ⟨h₁,h₂,(h.2.2.2.1 _ hi).1⟩
  let input := fun x => (C.arm.code,nameQ (canonical C.I x))
  have hrun (x) : ∃ xs, Prints c (input x) (xs.map vecCode) ∧
      siteAnswer C.D (canonical C.I x) xs := by
    have hv : 0 < canonical C.I x ∧ canonical C.I x < 1 ∧ C.D.finiteChain (canonical C.I x) :=
      hdom x
    obtain ⟨hh,hh'⟩ := hc _ _ h.1 _ hv.1 hv.2.1
    exact hh' (hh.mpr hv.2.2)
  choose xs hxs hs using hrun
  have hi : Computable input :=
    (Computable.const _).pair (Alg.name.comp (canonical_prim C.I)).to_comp
  have hg : Computable (fun x => (xs x).map vecCode) := printed_total hi hxs
  refine ⟨_,hg.pair (Computable.const (approx,modulus,bound)),fun x hx => ?_⟩
  have he : canonical C.I x = readQ x := ite_eq_left hx
  have hsite := hs x
  have hv := hdom x
  rw [he] at hsite hv
  have hf := hr _ _ h.1 _ hv
  exact ⟨hx,⟨xs x,rfl,hsite⟩,hf.2.1,hf.2.2.1⟩

theorem pi03.pull {U X : Type} [Primcodable U] [Primcodable X]
    {p : U → Prop} (hp : pi03 p) {f : X → U} (hf : Computable f) :
    pi03 (fun x => p (f x)) := by
  obtain ⟨D,hD,h⟩ := hp
  exact ⟨_,cp_pull hD ((hf.comp Computable.fst).pair Computable.snd),fun x => h _⟩

namespace Reduction
variable {give : QCode → Advice} {yes : QCode → Prop}

theorem enrich (hg : Computable give)
    (hv : ∀ x, C.I.valid x → C.certified (x,give x)) (h : completeOn C.I yes) :
    promisedComplete C.certified (fun z => yes z.1) := by
  refine ⟨⟨_,h.1.pull (Computable.fst (β := Advice)),fun z hz =>
    ⟨fun h => h.2,fun h => ⟨hz.1,h⟩⟩⟩,fun p hp => ?_⟩
  obtain ⟨f,hf,he⟩ := h.2 p hp
  exact ⟨_,hf.pair (hg.comp hf),fun e => ⟨hv _ (he e).1,(he e).2⟩⟩

theorem enrich_promise (hg : Computable give)
    (hv : ∀ x, C.I.valid x → C.certified (x,give x))
    {Z O : QCode → Prop} (h : noRecognizer C.I.valid Z O) :
    noRecognizer C.certified (fun z => Z z.1) (fun z => O z.1) := by
  have hm := Computable.id.pair hg
  exact ⟨fun ⟨r,hr,he⟩ => h.1 ⟨_,re_pre hr hm,fun x hx => he _ (hv x hx)⟩,
    fun ⟨r,hr,he⟩ => h.2 ⟨_,re_pre hr hm,fun x hx => he _ (hv x hx)⟩⟩

end Reduction

theorem Candidate.spectrum.advice (h : spectrum C) : supplemented C := by
  obtain ⟨give,hg,hv⟩ := h.give
  refine ⟨⟨give,hg,hv⟩,fun ι => ?_⟩
  obtain ⟨hm,hb,hr⟩ := h.decide ι
  have cover (B : Schedule) (h : bothProblems C ι B) : bothSupplemented C ι B :=
    ⟨Reduction.enrich hg hv h.1,Reduction.enrich hg hv h.2⟩
  exact ⟨cover _ hm,fun K hk => cover _ (hb K hk),Reduction.enrich_promise hg hv hr⟩

end Competing
