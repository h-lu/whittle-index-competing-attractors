module
public import Solutions.Reduction.Finite

/-! Explicit Π⁰₃ membership tests. Both tests include canonical quota
validity. Pairing the two size offsets makes the Cauchy test a single
universal quantifier. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter Topology
namespace Competing
open Alg Candidate
open scoped Classical

theorem Segment.valid_test (I : Segment) : PrimrecPred I.valid := by
  have x := PR.input (id : QCode → _)
  have q := x.qread
  refine ((q.qname.eq x).and (((PR.const I.left).le q).and (q.le (.const I.right)))).direct.of_eq ?_
  intro s
  simp [Segment.valid,Segment.closed]

theorem cp_pull {X U : Type} [Primcodable X] [Primcodable U]
    {p : U → Prop} (hp : ComputablePred p) {f : X → U} (hf : Computable f) :
    ComputablePred (fun x => p (f x)) := ⟨_,hp.decide.comp hf⟩

namespace Reduction

def tol (i : ℕ) : ℝ := 1/((i:ℝ)+1)
theorem tol_pos (i : ℕ) : 0 < tol i := by unfold tol;positivity
theorem tol_small {ε : ℝ} (hε : 0 < ε) : ∃ i, tol i < ε :=
  (tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hε)).exists

abbrev Inputs := QCode × ℕ × ℕ × ℕ

theorem cp_test (I : Segment) {f g : Inputs → ℚ} (hf : Computable f) (hg : Computable g) :
    ComputablePred (fun p : Inputs => I.valid p.1 ∧
      dist (f p:ℝ) (g p:ℝ) < tol p.2.1) := by
  let P := fun p : QCode × ℕ × ℚ × ℚ =>
    I.valid p.1 ∧ |p.2.2.1 - p.2.2.2| < 1/((p.2.1:ℚ)+1)
  have hp : PrimrecPred P := by
    have p := PR.input (id : QCode × ℕ × ℚ × ℚ → _)
    have hI : Test id (fun x : QCode × ℕ × ℚ × ℚ => I.valid x.1) :=
      ⟨_,I.valid_test.comp Primrec.fst,fun _ => Iff.rfl⟩
    exact (hI.and (((p.snd.snd.fst.minus p.snd.snd.snd).map absQ).lt
      ((PR.const 1).div (p.snd.fst.rat.add (.const 1))))).direct
  have hc : ComputablePred P := ⟨_,hp.decide.to_comp⟩
  refine (cp_pull hc (Computable.fst.pair
    ((Computable.fst.comp Computable.snd).pair (hf.pair hg)))).of_eq ?_
  intro p
  simp only [P,tol,Real.dist_eq]
  exact and_congr_right fun _ => by
    rw [← Rat.cast_lt (K := ℝ)]
    push_cast
    rfl

theorem cp_zero (I : Segment) {G : QCode → ℕ → ℝ} {g : QCode × ℕ → ℚ}
    (hg : Computable g) (he : ∀ x n, G x n = g (x,n)) :
    pi03 (fun x => I.valid x ∧ Tendsto (G x) atTop (𝓝 0)) := by
  let f : Inputs → ℚ := fun z => g (z.1,z.2.2.1+z.2.2.2)
  have p := PR.input (id : Inputs → _)
  have hf : Computable f := hg.comp
    (p.fst.pair (p.snd.snd.fst.nadd p.snd.snd.snd)).direct.to_comp
  refine ⟨_,cp_test I hf (Computable.const 0),fun x => ?_⟩
  simp only [f,Rat.cast_zero,← he]
  constructor
  · rintro ⟨hv,h⟩ i
    obtain ⟨n,hn⟩ := Metric.tendsto_atTop.mp h _ (tol_pos i)
    exact ⟨n,fun k => ⟨hv,hn _ (Nat.le_add_right n k)⟩⟩
  intro h
  obtain ⟨_,hv⟩ := h 0
  refine ⟨(hv 0).1,Metric.tendsto_atTop.mpr fun ε hε => ?_⟩
  obtain ⟨i,hi⟩ := tol_small hε
  obtain ⟨n,hn⟩ := h i
  refine ⟨n,fun m hm => ?_⟩
  have hh := (hn (m-n)).2
  rw [Nat.add_sub_of_le hm] at hh
  exact hh.trans hi

theorem cp_cauchy (I : Segment) {G : QCode → ℕ → ℝ} {g : QCode × ℕ → ℚ}
    (hg : Computable g) (he : ∀ x n, G x n = g (x,n)) :
    pi03 (fun x => I.valid x ∧ ∃ v, Tendsto (G x) atTop (𝓝 v)) := by
  let f : Inputs → ℚ := fun z => g (z.1,z.2.2.1+z.2.2.2.unpair.1)
  let f' : Inputs → ℚ := fun z => g (z.1,z.2.2.1+z.2.2.2.unpair.2)
  have p := PR.input (id : Inputs → _)
  have a := p.snd.snd.snd.map Primrec.unpair
  have hf : Computable f := hg.comp (p.fst.pair (p.snd.snd.fst.nadd a.fst)).direct.to_comp
  have hf' : Computable f' := hg.comp (p.fst.pair (p.snd.snd.fst.nadd a.snd)).direct.to_comp
  refine ⟨_,cp_test I hf hf',fun x => ?_⟩
  simp only [f,f',← he]
  constructor
  · rintro ⟨hv,v,h⟩ i
    obtain ⟨n,hn⟩ := Metric.cauchySeq_iff.mp h.cauchySeq _ (tol_pos i)
    exact ⟨n,fun k => ⟨hv,hn _ (Nat.le_add_right _ _) _ (Nat.le_add_right _ _)⟩⟩
  intro h
  obtain ⟨_,hv⟩ := h 0
  refine ⟨(hv 0).1,cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.mpr fun ε hε => ?_)⟩
  obtain ⟨i,hi⟩ := tol_small hε
  obtain ⟨n,hn⟩ := h i
  refine ⟨n,fun j hj l hl => ?_⟩
  have hh := (hn (Nat.pair (j-n) (l-n))).2
  rw [Nat.unpair_pair,Nat.add_sub_of_le hj,Nat.add_sub_of_le hl] at hh
  exact hh.trans hi

theorem membership {d : ℕ} {C : Construction d} (h : C.arm.good)
    (ι : Starts d) {B : Schedule} (hb : named B) :
    pi03 (fun x => C.I.valid x ∧ C.tendsGap ι B 0 x) ∧
    pi03 (fun x => C.I.valid x ∧ C.convergesW ι B x) := by
  obtain ⟨g,w,hg,hw,he⟩ := eval_values h hb ι
  exact ⟨cp_zero C.I (G := fun x => gapSeq C.D ι (B (readQ x)))
    hg (fun x n => (he x n).1),cp_cauchy C.I (G := fun x => rewardSeq C.D ι (B (readQ x)))
      hw (fun x n => (he x n).2)⟩

end Reduction
end Competing
