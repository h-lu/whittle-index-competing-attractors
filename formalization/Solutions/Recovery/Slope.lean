module
public import Solutions.Recovery.Frequency
public import Solutions.Recovery.Frontier

/-! The upper line is attained at every sufficiently small positive
allowance by prefix rationing at a maximizing labelled state. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter Topology
open scoped Classical
namespace Competing
open Support Candidate
variable {d : ℕ} {b : Budget} {C : Construction d} {ι : Initial d b} {h : Bias d} {M : ℝ}

theorem Construction.poisson.linear (hh : C.poisson ι h) (ha : C.arm.good) (hp : prices C)
    (hm : IsGreatest (C.advantages ι h) M) :
    ∃ r : ℝ, 0 < r ∧ ∀ δ ∈ Set.Icc (0:ℝ) r, C.D.frontier b ι δ = δ*M := by
  have hn := hh.max_nonneg hm
  have hu {δ} (hδ : 0 ≤ δ) := hh.frontier_upper ha hp hn (fun x a h => hm.2 ⟨x,a,h,rfl⟩) hδ
  rcases hn.eq_or_lt with he|he
  · subst M
    exact ⟨1,one_pos,fun δ hδ => le_antisymm (hu hδ.1) (by
      rw [mul_zero]; exact (Arm.frontier_cap ha.1 ι hδ.1).1)⟩
  obtain ⟨x,a,hx,hv⟩ := hm.1
  obtain ⟨y,u,rfl,rfl⟩ := hx.joint_lift
  let f := fun z => if z = y then u else topK Fin.val z
  have hy : intervention y (f y) := by
    have hu : f y = u := by simp [f]
    intro hc
    rw [hu] at hc
    rw [hc,hh.2.1 _ (counts_valid y)] at hv
    exact he.ne hv
  refine ⟨_,Arm.changed_positive ha.1 ha.pos f ι hy,fun δ hδ => le_antisymm (hu hδ.1) ?_⟩
  have hl := ration.lower ha.1 ha.pos hδ.1 f ι
  rw [min_eq_left hδ.2] at hl
  refine (mul_le_mul_of_nonneg_right hl hn).trans ((hh.gain_lower ha hp hn (ration δ f) ?_).trans
    (Arm.gain_le ha.1 (Arm.ration_bound ha.1 hδ.1 f ι)))
  intro p z v hs hi
  have heq := ration.used hs hi
  subst v
  by_cases hz : z = y
  · subst z
    simpa only [f,ite_true,eq_self] using hv.ge
  have hf : f z = topK Fin.val z := by simp [f,hz]
  exact (hi (by rw [hf,wip_counts])).elim

theorem Candidate.prices.slope (hp : prices C) (ha : C.arm.good) : slopeAtZero C := by
  intro b _ ι h hh
  obtain ⟨M,hm⟩ := C.advantage_max ι h
  obtain ⟨r,hr,hl⟩ := hh.linear ha hp hm
  refine ⟨M,hm,tendsto_const_nhds.congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hr)] with δ hδ hu
  have hd : 0 < δ := hδ
  rw [hl _ ⟨hd.le,(show δ < r from hu).le⟩,mul_div_cancel_left₀ _ hd.ne']

theorem Construction.prefix_bound (ha : C.arm.good) (b : Budget)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    (∀ p : Past d b, follows (C.limited δ) p → dates p ≤ ⌊(p.length:ℝ)*δ⌋₊) ∧
    ∀ ι : Initial d b, C.D.frequency (C.limited δ) ι ≤ δ := by
  rw [C.limited_eq]
  exact ⟨ration.prefix hδ,Arm.ration_bound ha.1 hδ _⟩

end Competing
