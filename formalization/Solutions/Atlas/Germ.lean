module
public import Solutions.Atlas.Deform

/-! Continuation of all phases. The moving arrows themselves give
recurrence, hence rationality at a nearby rational parameter. This
identifies the constant terms as rational without solving a branch LP. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Filter Topology Function
namespace Competing.Atlas
variable {d k : ℕ} {q r : ℝ} {x : V d} {A : RationalArm d}

theorem rat_sides {p : ℝ → Prop} (h : ∀ᶠ u in 𝓝 q, p u) :
    ∃ a b : ℚ, a < q ∧ q < b ∧ p a ∧ p b := by
  obtain ⟨δ,hδ,h⟩ := Metric.mem_nhds_iff.mp h
  obtain ⟨a,ha,ha'⟩ := exists_rat_btwn (sub_lt_self q hδ)
  obtain ⟨b,hb,hb'⟩ := exists_rat_btwn (lt_add_of_pos_right q hδ)
  exact ⟨a,b,ha',hb,h (by rw [Metric.mem_ball,Real.dist_eq,abs_lt]; constructor <;> linarith),
    h (by rw [Metric.mem_ball,Real.dist_eq,abs_lt]; constructor <;> linarith)⟩

theorem strictly_positive (h : A.good) (hx : A.real.chain q x) (j) : 0 < x j := by
  obtain ⟨y,hy,rfl⟩ := hx.prev h.1
  have hn : ∑ i, ∑ a, z q y i a ≠ 0 := (Support.priority_total hy.1 q).trans_ne one_ne_zero
  obtain ⟨i,hi,he⟩ := exists_ne_zero_of_sum_ne_zero hn
  obtain ⟨a,ha,ha'⟩ := exists_ne_zero_of_sum_ne_zero he
  rw [Arm.fluid_apply]
  have hn' (i) (a) : 0 ≤ z q y i a * A.real.P a i j :=
    mul_nonneg (Support.priority_pos hy.1 _ _ _) (h.pos i a j).le
  exact sum_pos' (fun i _ => sum_nonneg (fun a _ => hn' i a))
    ⟨i,hi,sum_pos' (fun a _ => hn' i a)
      ⟨a,ha,mul_pos ((Support.priority_pos hy.1 _ _ _).lt_of_ne ha'.symm) (h.pos i a j)⟩⟩

theorem Direction.safe (B : Direction q) (hx : simplex x) (hp : ∀ i, 0 < x i)
    (hm : Margins q r x) (hr : 0 < r) :
    ∀ᶠ u in 𝓝 q, Safe r q x u (B.slide u x) := by
  refine (B.valid hx).and (eventually_all.mpr fun i => ?_)
  have ht : 4*r < B.shift q (x i) := by
    rw [B.base]
    exact (hm i).1.resolve_left (hp i).ne'
  have hb (a : ℝ) (h : a = q ∨ 4*r < |a-q|) :
      ∀ᶠ u in 𝓝 q, Side r (q-a) (u-B.shift u a) := by
    have hg : q-a = 0 ∨ 4*r < |q-a| := by
      rw [sub_eq_zero,eq_comm,abs_sub_comm]; exact h
    simpa only [map_sub,B.quota] using B.side hg hr
  refine ((B.continuous _).continuousAt.eventually (lt_mem_nhds ht)).and ?_
  simpa only [before,through,apply,map_sum] using
    (hb _ (hm i).2.1).and (hb _ (hm i).2.2)

theorem rationalize {a : Fin k → V d} (B : Direction q) (h : A.good)
    (f : Equiv.Perm (Fin k)) {J : Segment} (hj : J.nontrivial)
    (hq : q ∈ J.inside) (hf : ∀ u ∈ J.closed, A.real.finiteChain u)
    (hs : ∀ᶠ u in 𝓝 q, ∀ i, simplex (B.slide u (a i)) ∧
      A.real.fluid u (B.slide u (a i)) = B.slide u (a (f i))) :
    ∃ L : AffineList d k, L.perm = f ∧ ∀ u i, L.site u i = B.slide u (a i) := by
  obtain ⟨v,_,_,_,⟨hv,hs⟩,_⟩ := rat_sides
    ((show ∀ᶠ u in 𝓝 q, u ∈ J.inside from Ioo_mem_nhds hq.1 hq.2).and hs)
  have hc (i) : A.real.chain v (B.slide v (a i)) := by
    have he : Semiconj (fun j => B.slide v (a j)) f (A.real.fluid v) :=
      fun j => (hs j).2.symm
    obtain ⟨n,hn,hf⟩ := f.injective.mem_periodicPts i
    obtain ⟨_,hp⟩ := Arm.period_of_return (D := A.real) (q := v) (hs i).1 hn
      ((he.iterate_right n i).symm.trans (congrArg (fun j => B.slide v (a j)) hf))
    exact hp.chain h.1
  have hv' := J.inside_closed hv
  have hy := hj.inside01 hv'
  choose b hb using fun i =>
    RationalArm.rational_site h.1 ⟨hy.1.le,hy.2.le⟩ (hf _ hv') (hc i)
  refine ⟨⟨fun i j => b i j - v * B.b (a i j),fun i j => B.b (a i j),f⟩,rfl,fun u i => ?_⟩
  ext j
  have he : B.shift v (a i j) = (b i j:ℝ) := congrArg (fun z : V d => z j) (hb i)
  simp only [AffineList.site,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,realVec,vec,
    Rat.cast_sub,Rat.cast_mul,Direction.apply,← he,Direction.shift_eq]
  ring

theorem germ (h : A.good) {J : Segment} (hj : J.nontrivial) (hq : q ∈ J.inside)
    (hi : Irrational q) (hf : ∀ u ∈ J.closed, A.real.finiteChain u) :
    ∃ k, ∃ L : AffineList d k, ∃ r : ℚ, 0 < (r:ℝ) ∧
      (∀ x, A.real.chain q x → ∃ i, x = L.site q i) ∧
      (∀ i j, i ≠ j → (flowL d + 6:ℝ)*r < tv (L.site q i) (L.site q j)) ∧
      ∀ᶠ u in 𝓝 q, ∀ i, Safe r q (L.site q i) u (L.site u i) ∧
        A.real.fluid u (L.site u i) = L.site u (L.perm i) := by
  have hc := hf _ (J.inside_closed hq)
  let S := {a // A.real.chain q a}
  let : Fintype S := Set.Finite.fintype hc
  let e := (Fintype.equivFin S).symm
  let a := fun i => (e i).val
  have ha (i) : A.real.chain q (a i) := (e i).property
  have hin : Injective a := fun _ _ he => e.injective (Subtype.ext he)
  have he (x) : A.real.chain q x ↔ ∃ i, x = a i := by
    constructor
    · intro hx
      obtain ⟨i,hi⟩ := e.surjective (⟨x,hx⟩ : S)
      exact ⟨i,by rw [show a i = _ from congrArg Subtype.val hi]⟩
    · rintro ⟨i,rfl⟩; exact ha i
  obtain ⟨δ,hδ⟩ := hc.frame h.1 hin he
  choose g hg using fun i => (hδ.2.1 i).2.2.1
  have hg' : Surjective g := by
    intro j
    obtain ⟨i,hi⟩ := (hδ.2.1 j).2.2.2
    exact ⟨i,hin ((hg _).symm.trans hi)⟩
  let f := Equiv.ofBijective g ⟨Finite.injective_iff_surjective.mpr hg',hg'⟩
  obtain ⟨B⟩ := direction hi
  have hs : ∀ᶠ u in 𝓝 q, ∀ i, Safe δ q (a i) u (B.slide u (a i)) ∧
      A.real.fluid u (B.slide u (a i)) = B.slide u (a (f i)) := by
    refine eventually_all.mpr fun i => ?_
    refine (B.safe (ha i).1 (strictly_positive h (ha i)) (hδ.2.1 i).2.1 hδ.1).and ?_
    filter_upwards [B.step A (ha i).1] with u hu
    rw [hu,hg]; rfl
  obtain ⟨L,hl,hs'⟩ := rationalize B h f hj hq hf
    (hs.mono fun _ ht i => ⟨(ht i).1.1,(ht i).2⟩)
  have hq' (i) : L.site q i = a i := by rw [hs',B.self]
  refine ⟨_,L,δ/2,by push_cast; exact half_pos hδ.1,fun x hx => ?_,fun i j hij => ?_,?_⟩
  · simpa only [hq'] using (he x).mp hx
  · rw [hq',hq']
    push_cast
    linarith [hδ.2.2 i j hij,hδ.1,mul_pos (flowL_pos d) hδ.1]
  filter_upwards [hs] with u hu i
  rw [hq',hs',hs',hl]
  refine ⟨⟨(hu i).1.1,fun j => ?_⟩,(hu i).2⟩
  have shrink (a b) (hh : Side δ a b) : Side (↑(δ/2:ℚ)) a b := by
    push_cast
    rcases hh with h|h|h
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨h.1,by linarith [h.2,hδ.1]⟩)
    exact Or.inr (Or.inr ⟨h.1,by linarith [h.2,hδ.1]⟩)
  obtain ⟨hp,hb,ht⟩ := (hu i).1.2 j
  exact ⟨by push_cast; linarith [hδ.1],shrink _ _ hb,shrink _ _ ht⟩

end Competing.Atlas
