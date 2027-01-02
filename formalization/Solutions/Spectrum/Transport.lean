module
public import Solutions.Spectrum.Limits
public import Solutions.Reduction.Finite

/-! Effective transport of rational sequences, with a total transformation
of source codes even on partial inputs. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter Topology Encodable
namespace Competing.Spectrum
open Alg

def clamp (q : ℚ) := max 0 (min q 1)
theorem clamp_mem (q : ℚ) : clamp q ∈ Set.Icc (0:ℚ) 1 :=
  ⟨le_max_left _ _,max_le zero_le_one (min_le_right _ _)⟩
theorem clamp_eq {q : ℚ} (h : q ∈ Set.Icc (0:ℚ) 1) : clamp q = q := by
  rw [clamp,min_eq_left h.2,max_eq_right h.1]

theorem pr_clamp : Primrec clamp := by
  have q := PR.input (id : ℚ → _)
  have t := (q.le (.const 1)).ite q (.const 1)
  refine (((PR.const 0).le t).ite t (.const 0)).direct.of_eq ?_
  intro x
  simp only [id,clamp,max_def,min_def]

theorem clamp_dist {y : ℝ} (hy : y ∈ unit) (q : ℚ) :
    dist (clamp q:ℝ) y ≤ |(q:ℝ)-y| := by
  obtain ⟨h1,h2⟩ := hy
  rw [Real.dist_eq,clamp,Rat.cast_max,Rat.cast_min,Rat.cast_zero,Rat.cast_one]
  rcases lt_or_ge (q:ℝ) 0 with h|h
  · rw [min_eq_left (by linarith),max_eq_left h.le,abs_of_nonpos (by linarith),
      abs_of_nonpos (by linarith)]; linarith
  rcases le_or_gt (q:ℝ) 1 with hq|hq
  · rw [min_eq_left hq,max_eq_right h]
  rw [min_eq_right hq.le,max_eq_right zero_le_one,abs_of_nonneg (by linarith),
      abs_of_nonneg (by linarith)];linarith

abbrev Mapper := ℚ × ℕ → ℚ
def fits (F : Mapper) (f : ℝ → ℝ) :=
  ∀ a, unitSequence a →
    let b := fun n => F (a n,n)
    unitSequence b ∧ hull (values b) = hull (f ∘ values a)

theorem effective_map {f : ℝ → ℝ} (he : effectiveScalar U f) (hf : Set.MapsTo f unit unit) :
    ∃ F : Mapper, Computable F ∧ fits F f := by
  obtain ⟨c,_,hc,_⟩ := he
  let eps := fun n : ℕ => 1/((n:ℚ)+1)
  let key := fun z : ℚ × ℕ => (nameQ (clamp z.1),nameQ (eps z.2))
  have p := PR.input (id : ℚ × ℕ → _)
  have hk : Computable key := (((p.fst.map pr_clamp).qname).pair
    ((PR.const 1).div (p.snd.rat.add (.const 1))).qname).direct.to_comp
  have hx (z : ℚ × ℕ) : ∃ v : ℚ, Prints c (key z) (nameQ v) ∧
      |(v:ℝ) - f (clamp z.1)| ≤ eps z.2 := by
    apply hc
    · rw [closed_U]
      exact within_values (a := fun _ => clamp z.1) (fun _ => clamp_mem _) 0
    · unfold eps; positivity
  choose g hg ha using hx
  have hg' : Computable (fun z => nameQ (g z)) := printed_total hk hg
  have hg'' : Computable g := (Alg.read.to_comp.comp hg').of_eq (fun _ => read_name _)
  refine ⟨_,pr_clamp.to_comp.comp hg'',fun a hu => ⟨fun _ => clamp_mem _,?_⟩⟩
  have hv := within_values hu
  have hb := within_values (a := fun n => clamp (g (a n,n))) (fun _ => clamp_mem _)
  apply hb.hull_eq (hv.map hf)
  apply acc_close
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    tendsto_one_div_add_atTop_nhds_zero_nat (fun _ => dist_nonneg) ?_
  intro n
  have h := ha (a n,n)
  simp only [clamp_eq (hu n),eps,Rat.cast_div,Rat.cast_one,Rat.cast_add,Rat.cast_natCast] at h
  exact (clamp_dist (hf (hv n)) _).trans h

theorem transform (F : Mapper) (hF : Computable F) :
    ∃ T : Program → Program, Computable T ∧
      ∀ p a, computes p a → computes (T p) (fun n => F (a n,n)) := by
  let run := fun z : Program × ℕ => z.1.eval (encode z.2)
  let read := fun k => readQ ((Encodable.decode k).getD (0,0))
  let out := fun (z : Program × ℕ) k => nameQ (F (read k,z.2))
  have hr : Partrec run := Nat.Partrec.Code.eval_part.comp
    Computable.fst (Computable.encode.comp Computable.snd)
  have hd : Computable read :=
    Alg.read.to_comp.comp (Computable.decode.option_getD (Computable.const _))
  have ho : Computable₂ out := Computable₂.mk
    (Alg.name.to_comp.comp (hF.comp ((hd.comp Computable.snd).pair
      (Computable.snd.comp Computable.fst))))
  obtain ⟨c,hc⟩ := program_of_part (hr.map ho)
  refine ⟨_,Nat.Partrec.Code.primrec₂_curry.to_comp.comp (Computable.const c)
    Computable.encode,fun p a h n => ?_⟩
  unfold Prints
  rw [Nat.Partrec.Code.eval_curry,← encode_prod_val,hc]
  have hu : encode (nameQ (a n)) ∈ run (p,n) := h n
  apply Part.mem_map
  exact (Part.mem_map_iff _).2 ⟨_,hu,by simp only [out,read,encodek,Option.getD_some,read_name]⟩

theorem forward {a : ℕ → ℚ} (ha : unitSequence a) (hc : Computable (nameQ ∘ a))
    {f : ℝ → ℝ} (he : effectiveScalar U f) (hf : Set.MapsTo f unit unit) :
    ∃ b, unitSequence b ∧ Computable (nameQ ∘ b) ∧ targetInterval b = hull (f ∘ values a) := by
  obtain ⟨F,hF,hg⟩ := effective_map he hf
  have h := (Alg.read.to_comp.comp hc).of_eq (g := a) (fun n => read_name _)
  exact ⟨_,(hg a ha).1,Alg.name.to_comp.comp (hF.comp (h.pair Computable.id)),(hg a ha).2⟩

theorem backward {f : ℝ → ℝ} (hm : MonotoneOn f unit) (hc : ContinuousOn f unit)
    (hb : Set.BijOn f unit unit)
    (he : effectiveScalar U (Function.invFunOn f unit)) :
    ∃ T : Program → Program, Computable T ∧
      ∀ p a, computes p a → unitSequence a →
        ∃ b, computes (T p) b ∧ unitSequence b ∧ f '' targetInterval b = targetInterval a := by
  obtain ⟨F,hF,hg⟩ := effective_map he hb.surjOn.mapsTo_invFunOn
  obtain ⟨T,hT,ht⟩ := transform F hF
  refine ⟨T,hT,fun p a hp ha =>
    ⟨_,ht p a hp,(hg a ha).1,?_⟩⟩
  let v := Function.invFunOn f unit ∘ values a
  have hv : Within v := (within_values ha).map hb.surjOn.mapsTo_invFunOn
  have h : f ∘ v = values a := funext fun n =>
    hb.surjOn.rightInvOn_invFunOn (within_values ha n)
  change f '' hull (values fun n => F (a n,n)) = hull (values a)
  rw [(hg a ha).2,← hv.hull_map hb.mapsTo hm hc,h]

theorem map_interval {u : ℕ → ℚ} (hu : unitSequence u) (hw : Computable (nameQ ∘ u)) {f : ℝ → ℝ} (hm : MonotoneOn f unit)
    (hc : ContinuousOn f unit) (hb : Set.MapsTo f unit unit) (he : effectiveScalar U f) :
    let S := f '' targetInterval u
    (∃ a b, 0 ≤ a ∧ a ≤ b ∧ b ≤ 1 ∧ S = Set.Icc a b) ∧
      ∃ a, unitSequence a ∧ Computable (nameQ ∘ a) ∧ targetInterval a = S := by
  have ht := within_values hu
  have hv := ht.map hb
  obtain ⟨a,ha,hg,ha'⟩ := forward hu hw he hb
  have h := ht.hull_map hb hm hc
  exact ⟨⟨liminf (f ∘ values u) atTop,limsup (f ∘ values u) atTop,
    (hv.member hv.endpoints.1).1,(hv.cover hv.endpoints.2).1,
    (hv.member hv.endpoints.2).2,h.symm⟩,a,ha,hg,ha'.trans h⟩

end Competing.Spectrum
