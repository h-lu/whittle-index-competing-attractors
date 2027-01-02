module
public import Solutions.Atlas.Germ

/-! Finitely many strict tests persist together. Absent directed grid
edges have strictly positive slack, even if present edges are on a tie. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter Topology
namespace Competing.Atlas
variable {d k n : ℕ} {D : Arm d} {q u w r : ℝ} {x y v : V d}
  {A : RationalArm d} {J : Segment} {L : AffineList d k}
  {R : Grid d (n+1) → Grid d (n+1) → Prop}

theorem Safe.rebase (hu : Safe r q x u y) (hw : Safe r q x w v) (hr : 0 < r) :
    Safe r u y w v := by
  have he (a b c : ℝ) (h : Side r a b) (g : Side r a c) : Side r b c := by
    rcases h with h|h|h <;> rcases g with g|g|g
    · exact Or.inl ⟨h.2,g.2⟩
    · linarith [h.1,g.1]
    · linarith [h.1,g.1]
    · linarith [h.1,g.1]
    · exact Or.inr (Or.inl ⟨by linarith [h.2],g.2⟩)
    · linarith [h.1,g.1]
    · linarith [h.1,g.1]
    · linarith [h.1,g.1]
    exact Or.inr (Or.inr ⟨by linarith [h.2],g.2⟩)
  exact ⟨hw.1,fun i => ⟨(hw.2 i).1,he _ _ _ (hu.2 i).2.1 (hw.2 i).2.1,
    he _ _ _ (hu.2 i).2.2 (hw.2 i).2.2⟩⟩

theorem site_cont (L : AffineList d k) (i) : Continuous fun q => L.site q i := by
  unfold AffineList.site; fun_prop

theorem mesh_near (hm : D.mesh q r (L.site q) n R) :
    ∀ᶠ u in 𝓝 q, D.mesh u r (L.site u) n R := by
  unfold Arm.mesh
  refine Eventually.and ?_ (Eventually.and (.of_forall fun _ => hm.2.1) ?_)
  · refine eventually_all.mpr fun a => eventually_all.mpr fun b => ?_
    by_cases hab : R a b
    · exact .of_forall fun _ _ => hab
    by_cases hh : simplex (Grid.pt a) ∧ simplex (Grid.pt b)
    · have ht := lt_of_not_ge (fun he => hab (hm.1 a b ⟨hh.1,hh.2,he⟩))
      have hc : Continuous fun u => D.fluid u (Grid.pt a) := by
        unfold Arm.fluid Arm.allocation; fun_prop
      have hv := tendsto_tv (tendsto_const_nhds (x := Grid.pt b)) (hc.tendsto q)
      exact (hv.eventually (lt_mem_nhds ht)).mono fun _ h he => (h.not_ge he.2.2).elim
    exact .of_forall fun _ h => (hh ⟨h.1,h.2.1⟩).elim
  refine eventually_all.mpr fun a => ?_
  by_cases h : R a a
  · obtain ⟨i,hi⟩ := hm.2.2 a h
    have hv := tendsto_tv (tendsto_const_nhds (x := Grid.pt a)) ((site_cont L i).tendsto q)
    exact ((hv.add_const _).eventually (gt_mem_nhds hi)).mono fun _ hu _ => ⟨i,hu⟩
  exact .of_forall fun _ hh => (h hh).elim

theorem exists_cell (h : A.good) (hj : J.nontrivial) (hq : q ∈ J.inside)
    (hi : Irrational q) (hf : ∀ u ∈ J.closed, A.real.finiteChain u) :
    ∃ (a b : ℚ) (k : ℕ) (L : AffineList d k) (r : ℚ) (n : ℕ), ∃ R,
      J.left < a ∧ a < q ∧ q < b ∧ b < J.right ∧ cell A.real a b r L n R := by
  obtain ⟨k,L,r,hr,he,hsep,hs⟩ := germ h hj hq hi hf
  obtain ⟨n,R,hm⟩ := Arm.mesh.complete h.1 (half_pos hr) he
  have hu : ∀ᶠ u in 𝓝 q, u ∈ J.inside := Ioo_mem_nhds hq.1 hq.2
  have hv : ∀ᶠ u in 𝓝 q, ∀ i j, i ≠ j →
      (flowL d + 6 : ℝ)*r < tv (L.site u i) (L.site u j) := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases h : i ≠ j
    · exact ((tendsto_tv ((site_cont L i).tendsto q) ((site_cont L j).tendsto q)).eventually
        (lt_mem_nhds (hsep i j h))).mono fun _ he _ => he
    exact .of_forall fun _ he => (h he).elim
  have ht : ∀ᶠ u in 𝓝 q, ∀ i, tv (L.site u i) (L.site q i) < r/4 :=
    eventually_all.mpr fun i => (tendsto_tv_self ((site_cont L i).tendsto q)).eventually
      (gt_mem_nhds (by positivity))
  have hg : ∀ᶠ u in 𝓝 q, flowL d * |u-q| < gridRadius d n/2 := by
    have hc : Continuous (fun u => (flowL d:ℝ) * |u-q|) := by fun_prop
    exact (hc.tendsto q).eventually (gt_mem_nhds (by simpa using half_pos (gridRadius_pos h.1.1 n)))
  obtain ⟨a,b,ha,hb,⟨ha',sa,va,ta,ga,ma⟩,hb',sb,_,tb,gb,_⟩ :=
    rat_sides (hu.and (hs.and (hv.and (ht.and (hg.and (mesh_near hm))))))
  refine ⟨a,b,k,L,r,n,R,by exact_mod_cast ha'.1,ha,hb,by exact_mod_cast hb'.2,
    hr,?_,fun i => ?_,va,ma⟩
  · rw [abs_of_neg (sub_neg.mpr ha)] at ga
    rw [abs_of_pos (sub_pos.mpr hb)] at gb
    linarith
  refine ⟨(sa i).1.rebase (sa i).1 hr,(sa i).1.rebase (sb i).1 hr,(sa i).2,(sb i).2,?_⟩
  have hbi := tb i
  rw [tv_symm] at hbi
  linarith [ta i,tv_triangle (L.site a i) (L.site q i) (L.site b i)]

variable {C : Construction d}

theorem focus (hj : C.J.nontrivial) :
    C.quotaAt boundaryLimit ∈ C.J.inside ∧ Irrational (C.quotaAt boundaryLimit) := by
  have ht : 3/5 < boundaryLimit := (lt_limit _).mpr (by norm_num)
  have hu : boundaryLimit < 4/5 := by nlinarith [limit_sq,limit_positive]
  have hl : C.quotaAt (3/5) = C.J.left := by unfold Construction.quotaAt; ring
  have hr : C.quotaAt (4/5) = C.J.right := by unfold Construction.quotaAt; ring
  refine ⟨⟨hl ▸ C.quota_strict hj ht,hr ▸ C.quota_strict hj hu⟩,?_⟩
  rintro ⟨z,hz⟩
  apply boundaryLimit_irr.ne_rat (C.scaleQ z)
  rw [C.cast_scaleQ,hz,C.scale_quota hj]

end Competing.Atlas
