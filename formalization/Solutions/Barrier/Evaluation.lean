module
public import Solutions.Barrier.Tree
public import Solutions.Integrated.Lemma3_4

/-! Rational computation and continuity of the actual inter-orbit cost. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter Topology Encodable
open scoped Classical
namespace Competing
namespace Alg
variable {X U W B T : Type} [Primcodable U] [Primcodable W] [Primcodable B] [Primcodable T]
  {u : X → U} {a : X → W}

/-- Translate input and output of a possibly partial algorithm, on the
same promised set. No bound on its running time is used. -/
theorem PR.recode (ha : PR u a) (c : Program) {k : B → T} (hk : Primrec k) :
    ∃ p : Program, ∀ x y, Prints c (a x) y → Prints p (u x) (k y) := by
  obtain ⟨f,hf,he⟩ := ha
  let run := fun z => c.eval (encode (f z))
  have hr : Partrec run := Nat.Partrec.Code.eval_part.comp
    (Computable.const c) (Computable.encode.comp hf.to_comp)
  by_cases hb : Nonempty B
  · let b := Classical.choice hb
    have ho : Computable₂ (fun (_ : U) (n : ℕ) => k ((Encodable.decode n).getD b)) :=
      Computable₂.mk (hk.to_comp.comp ((Computable.decode.comp Computable.snd).option_getD
        (Computable.const b)))
    obtain ⟨p,hp⟩ := program_of_part (hr.map ho)
    refine ⟨p,fun x y h => ?_⟩
    unfold Prints
    rw [hp]
    apply Part.mem_map
    exact (Part.mem_map_iff _).mpr ⟨encode y,by unfold run; rw [he]; exact h,
      by simp [encodek]⟩
  exact ⟨c,fun _ y _ => (hb ⟨y⟩).elim⟩

theorem VR.print {d : X → ℕ} {x : ∀ a, V (d a)} (h : VR u x) :
    ∃ f : ∀ a, QVec (d a), PR u (fun a => vecCode (f a)) ∧ ∀ a, x a = realVec (f a) := by
  have hq (a : X) (i : Fin (d a)) : ∃ q : ℚ, x a i = q := by
    obtain ⟨f,_,hf⟩ := h.2 (fun _ : ℕ => a) (fun _ => i)
      (v := id) (PR.const _) (PR.const _)
    exact ⟨_,hf 0⟩
  choose f hf using hq
  refine ⟨f,h.1.ofFn ?_,fun a => ?_⟩
  · intro Y W _ v r i hr hi
    obtain ⟨g,hg,he⟩ := h.2 r i hr hi
    exact (hg.congr (h := fun y => f (r y) (i y))
      (fun y => Rat.cast_injective (α := ℝ) ((he y).symm.trans (hf _ _)))).qname
  · ext i; exact hf a i

end Alg
open Alg Candidate
variable {d : ℕ} {C : Construction d}

theorem Construction.phase_compute (C : Construction d) :
    ∃ f : ℚ → QVec d, Primrec (fun a => vecCode (f a)) ∧ ∀ a : ℚ, C.phase a = realVec (f a) := by
  have hv (k : ℕ) : VR (id : ℚ → _) (d := fun _ => d)
      (fun q => (C.D.fluid q)^[k] (realVec C.center)) := by
    induction k with
    | zero => exact (PR.const d).vr (a := fun _ => C.center) (PR.const _)
    | succ k ih =>
      simp only [Function.iterate_succ_apply']
      exact ih.fluid (A := fun _ => C.arm) (PR.input id).qr (PR.const _)
  obtain ⟨f,hf,he⟩ := (hv (C.land*C.L)).print
  exact ⟨f,hf.direct,he⟩

theorem Construction.phase_lip (h : C.arm.good) :
    ∃ n : ℕ, ∀ q r : ℝ, tv (C.phase q) (C.phase r) ≤ n * |q-r| := by
  unfold Construction.phase
  generalize C.land*C.L = m
  induction m with
  | zero => exact ⟨0,fun _ _ => by simp⟩
  | succ k ih =>
    obtain ⟨n,hn⟩ := ih
    refine ⟨flowL d * (1+n),fun q r => ?_⟩
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',Nat.cast_mul,Nat.cast_add,
      Nat.cast_one,mul_assoc,add_mul,one_mul]
    exact (Arm.flow_bound h.1 _ _ _ _).trans (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (hn q r)) (flowL_pos d).le)

theorem effectiveScalar.continuous {I : Segment} {f : ℝ → ℝ} (h : effectiveScalar I f) :
    ContinuousOn f I.closed := by
  obtain ⟨_,_,_,h⟩ := h
  intro q hq
  apply Metric.continuousWithinAt_iff.mpr
  intro ε hε
  obtain ⟨e,h0,h1⟩ := exists_rat_btwn hε
  obtain ⟨δ,hδ,_,ht⟩ := h e (by exact_mod_cast h0)
  refine ⟨δ,by exact_mod_cast hδ,fun r hr h' => ?_⟩
  rw [Real.dist_eq] at h' ⊢
  exact (ht _ hr _ hq h').trans_lt h1

theorem Candidate.twoMinima.phase {q : ℝ} (h : twoMinima C) (hg : C.arm.good)
    (hr : regions C) (hl : localStructure C) (hq : q ∈ C.I.closed) :
    simplex (C.phase q) ∧ C.B₀ q = C.D.passage q C.π (C.phase q) := by
  obtain ⟨_,_,_,he,hh,_⟩ := h q hq
  have ht := (hr.2.2.2.1 q (C.J.inside_closed (hl.2.1 hq))).1
  exact ⟨ht.1,he.between_eq hh.1 hg.1 hg.pos (Finset.mem_singleton_self _)
    (ht.iter_mem 0)⟩

theorem Candidate.twoMinima.effective (h : twoMinima C) (hg : C.arm.good)
    (hr : regions C) (hl : localStructure C) :
    ContinuousOn C.B₀ C.I.closed ∧ effectiveScalar C.I C.B₀ := by
  suffices effectiveScalar C.I C.B₀ from ⟨this.continuous,this⟩
  obtain ⟨R,hR,he⟩ := hl.domain
  obtain ⟨ap,md,_,hw⟩ := Solution.proves_lemma3_4
  have ha : effectivePassage (rateInput C.arm R) C.I.closed C.D ap md :=
    he ▸ (hw d C.arm hg R hR).2.1
  obtain ⟨f,hf,hef⟩ := C.phase_compute
  let u := fun p : ℚ × ℚ => (nameQ p.1,nameQ p.2)
  let input := rateInput C.arm R
  have hv : PR u (fun p => (input,nameQ p.1,vecCode C.πQ,vecCode (f p.1),nameQ p.2)) :=
    let p := PR.input u
    (PR.const _).pair (p.fst.pair ((PR.const _).pair ((p.fst.unname.map hf).pair p.snd)))
  obtain ⟨ap',hap⟩ := hv.recode ap (Primrec.id (α := QCode))
  obtain ⟨n,hn⟩ := Construction.phase_lip hg
  let mod := fun c : QCode => nameQ (readQ c / (1+n))
  have hm : Primrec mod := ((PR.input id).qread.div (PR.const _)).qname.direct
  have hp : PR nameQ (fun e => (input,nameQ e)) := (PR.const _).pair (PR.input _)
  obtain ⟨md',hmd⟩ := hp.recode md hm
  refine ⟨ap',md',?_,?_⟩
  · intro q ε hq hε
    obtain ⟨hs,hh⟩ := h.phase hg hr hl hq
    rw [hef] at hs hh
    obtain ⟨v,hv,ht⟩ := ha.1 q C.πQ (f q) ε hq hr.2.2.1 hs hε
    exact ⟨v,hap (q,ε) _ hv,by rw [hh]; exact ht⟩
  intro ε hε
  obtain ⟨δ,hδ,hm',ht⟩ := ha.2 ε hε
  refine ⟨δ/(1+n),by positivity,by simpa only [mod,read_name] using hmd ε _ hm',
    fun q hq r hr' hh => ?_⟩
  obtain ⟨hq',hq''⟩ := h.phase hg hr hl hq
  obtain ⟨hr',hr''⟩ := h.phase hg hr hl hr'
  rw [hq'',hr'']
  apply ht _ hq _ ‹r ∈ C.I.closed› _ _ _ _ hr.2.2.1 hq' hr.2.2.1 hr'
  push_cast at hh
  rw [tv_self]
  linarith [hn q r,(lt_div_iff₀ (show (0:ℝ) < 1+n by positivity)).mp hh]

end Competing
