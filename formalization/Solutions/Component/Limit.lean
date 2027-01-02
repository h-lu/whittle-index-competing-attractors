module
public import Solutions.Component.Block

/-! The compact set of possible limiting vertices on fine circular
lists through one specified state. The map is onto this set. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter Topology Function
namespace Competing.Round
variable {d : ℕ} {f : V d → V d} {x y : V d} {e b : ℝ}

def vertices (f : V d → V d) (x : V d) (e : ℝ) :=
  {y | ∃ r : Round f x e, ∃ i, r.p i = y}

def cluster (f : V d → V d) (x : V d) := ⋂ e > (0:ℝ), closure (vertices f x e)

theorem vertex (r : Round f x e) (t) : r.p t ∈ vertices f x e := ⟨r,t,rfl⟩

theorem mono (he : e ≤ b) : vertices f x e ⊆ vertices f x b := by
  rintro _ ⟨r,i,rfl⟩
  exact ⟨{ r with step := fun t => (r.step t).trans he },i,rfl⟩

theorem compact (f : V d → V d) (x) : IsCompact (cluster f x) := by
  refine (simplex_compact d).of_isClosed_subset
    (isClosed_iInter fun e => isClosed_iInter fun _ => isClosed_closure) ?_
  intro y hy
  refine closure_minimal (s := vertices f x 1) ?_ (simplex_closed d) (Set.mem_iInter₂.mp hy _ one_pos)
  rintro _ ⟨r,i,rfl⟩
  exact r.valid i

theorem simple (hy : y ∈ cluster f x) : simplex y := by
  have hz := Set.mem_iInter₂.mp hy 1 one_pos
  refine closure_minimal (s := vertices f x 1) ?_ (simplex_closed d) hz
  rintro _ ⟨r,i,rfl⟩
  exact r.valid i

theorem member (hx : ∀ e > 0, Nonempty (Round f x e)) : x ∈ cluster f x := by
  refine Set.mem_iInter₂.mpr fun e he => subset_closure ?_
  obtain ⟨r⟩ := hx e he
  exact ⟨r,0,r.base⟩

theorem limit {u : ℕ → V d} {a : ℕ → ℝ}
    (hu : Tendsto u atTop (𝓝 y)) (ha : Tendsto a atTop (𝓝 0))
    (hv : ∀ n, u n ∈ vertices f x (a n)) : y ∈ cluster f x := by
  refine Set.mem_iInter₂.mpr fun e he => isClosed_closure.mem_of_tendsto hu ?_
  filter_upwards [ha.eventually (gt_mem_nhds he)] with n hn
  exact subset_closure (mono (le_of_lt hn) (hv n))

theorem approx (hy : y ∈ cluster f x) :
    ∃ (r : ∀ n, Round f x (meshError n)) (i : ℕ → ℕ),
      Tendsto (fun n => (r n).p (i n)) atTop (𝓝 y) := by
  have hh (n) : ∃ r : Round f x (meshError n), ∃ i, dist ((r.p i)) y < meshError n := by
    obtain ⟨z,⟨r,i,rfl⟩,hz⟩ := Metric.mem_closure_iff.mp
      (Set.mem_iInter₂.mp hy _ (meshError_pos n)) _ (meshError_pos n)
    exact ⟨r,i,by rwa [dist_comm]⟩
  choose r i hi using hh
  exact ⟨r,i,tendsto_iff_dist_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds meshError_tendsto (fun _ => dist_nonneg) (fun n => (hi n).le))⟩

theorem shift_limit {a : ℕ → ℝ} (r : ∀ n, Round f x (a n)) (i : ℕ → ℕ)
    (hf : Continuous f) (ha : Tendsto a atTop (𝓝 0))
    (hu : Tendsto (fun n => (r n).p (i n)) atTop (𝓝 y)) :
    Tendsto (fun n => (r n).p (i n+1)) atTop (𝓝 (f y)) := by
  have ht := (hf.tendsto y).comp hu
  refine tendsto_iff_dist_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le
    (h := fun n => 2*a n + dist (f ((r n).p (i n))) (f y))
    tendsto_const_nhds ?_ (fun _ => dist_nonneg) ?_)
  · have hh := (ha.const_mul 2).add (tendsto_iff_dist_tendsto_zero.mp ht)
    simpa using hh
  intro j
  refine (dist_triangle _ (f ((r j).p (i j))) _).trans (add_le_add ?_ le_rfl)
  rw [dist_eq_norm]
  exact (tv_norm _ _).trans (mul_le_mul_of_nonneg_left ((r j).step _) (by norm_num))

theorem forward (hf : Continuous f) (hy : y ∈ cluster f x) : f y ∈ cluster f x := by
  obtain ⟨r,i,hu⟩ := approx hy
  exact limit (shift_limit r i hf meshError_tendsto hu) meshError_tendsto fun n => (r n).vertex _

theorem onto (hf : Continuous f) (hy : y ∈ cluster f x) : ∃ z ∈ cluster f x, f z = y := by
  obtain ⟨r,i,hi⟩ := approx hy
  choose j hj using fun n => (r n).prev (i n)
  obtain ⟨z,_,φ,hφ,ht⟩ := (simplex_compact d).tendsto_subseq
    (x := fun n => (r n).p (j n)) fun _ => Round.valid ..
  have ha := meshError_tendsto.comp hφ.tendsto_atTop
  refine ⟨z,limit ht ha (fun n => (r (φ n)).vertex _),?_⟩
  have hv := shift_limit (a := meshError ∘ φ) (fun n => r (φ n)) (j ∘ φ) hf ha ht
  exact tendsto_nhds_unique (hv.congr fun n => hj (φ n)) (hi.comp hφ.tendsto_atTop)

end Competing.Round
