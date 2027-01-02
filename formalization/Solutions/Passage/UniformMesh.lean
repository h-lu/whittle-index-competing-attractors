module
public import Solutions.Passage.Rank

/-! Exhaustive verification on a rational quota mesh. Near any limiting
quota the centres at that one quota suffice. Uniformity here uses only
a bound on the number of recurrent sites, not an algorithm for the sites. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter Topology
open scoped Classical
namespace Competing
variable {d k n : ℕ} {D : Arm d} {R : Domain d} {q r : ℝ}

def Arm.HasMesh (D : Arm d) (q r : ℝ) (k n : ℕ) :=
  ∃ a : Fin k → QVec d, ∃ T, D.mesh q r (fun i => realVec (a i)) n T

theorem Arm.eventual_mesh (hD : D.Stochastic) (hr : 0 < r)
    (a : Fin k → V d) (ha : ∀ x, D.chain q x → ∃ i, x = a i)
    {f : ℕ → ℝ} {g : ℕ → ℕ} (hf : Tendsto f atTop (𝓝 q)) (hg : Tendsto g atTop atTop) :
    ∀ᶠ j in atTop, D.HasMesh (f j) r k (g j) := by
  obtain ⟨n,hn⟩ := ((gridRadius_lim d).eventually (gt_mem_nhds (half_pos hr))).exists
  obtain ⟨b,hb⟩ := gridRound d n
  let c := fun i => Grid.frac (b (a i))
  let S := ⋃ i, {x | tv x (realVec (c i)) < r/2}
  have hs : IsOpen S := by
    apply isOpen_iUnion
    intro i
    exact isOpen_lt (show Continuous (fun x => tv x (realVec (c i))) by unfold tv; fun_prop)
      continuous_const
  have hsub (x) (hx : D.chain q x) : x ∈ S := by
    obtain ⟨i,rfl⟩ := ha x hx
    refine Set.mem_iUnion.mpr ⟨i,?_⟩
    change tv (a i) (Grid.pt (b (a i))) < r/2
    rw [tv_symm]
    exact ((hb _ hx.1).2).trans_lt hn
  obtain ⟨ε,hε,h⟩ := enclosure hD q hs hsub
  have hd := (gridRadius_lim d).comp hg
  have hl : Tendsto (fun j => (flowL d+2:ℝ)*gridRadius d (g j) + flowL d*|f j-q|) atTop
      (𝓝 0) := by
    simpa only [Function.comp_def,sub_self,abs_zero,mul_zero,zero_add] using
      (hd.const_mul (flowL d+2:ℝ)).add ((hf.sub_const q).abs.const_mul (flowL d:ℝ))
  filter_upwards [hl.eventually (gt_mem_nhds hε),hd.eventually (gt_mem_nhds (half_pos hr))]
    with j hj ht
  refine ⟨c,mesh.from_circles ?_⟩
  intro x hx
  have hh := h x ((hx.quota hD q).mono (le_of_lt hj))
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hh
  exact ⟨i,(add_lt_add (show tv x (realVec (c i)) < r/2 from hi) ht).trans_eq (add_halves _)⟩

theorem Domain.valid.meshes (h : R.valid D) (hD : D.Stochastic) :
    ∃ k : ℕ, ∀ r : ℝ, 0 < r → ∃ n : ℕ, ∀ q ∈ R.set, D.HasMesh q r k n := by
  obtain ⟨k,hk⟩ := h.cover
  refine ⟨k,fun r hr => ?_⟩
  by_contra! hn
  choose f hf hv using hn
  have hs : IsCompact R.set := by rw [R.set_eq]; exact isCompact_Icc
  obtain ⟨q,hq,g,hg,ht⟩ := hs.tendsto_subseq hf
  obtain ⟨a,ha⟩ := hk q hq
  obtain ⟨j,hj⟩ := (Arm.eventual_mesh hD hr a ha ht hg.tendsto_atTop).exists
  exact hv (g j) hj

def sample (l h : ℝ) (M j : ℕ) := max l (min h ((j:ℝ)/M))

theorem Domain.valid.sample_mem (h : R.valid D) (M j : ℕ) :
    sample R.lo R.hi M j ∈ R.set := by
  rw [R.set_eq]
  exact ⟨le_max_left ..,max_le (by exact_mod_cast h.bounds.2.1) (min_le_left ..)⟩

theorem Domain.valid.sample_close (h : R.valid D) (hq : q ∈ R.set) {M : ℕ} (hM : 0 < M) :
    ∃ j : Fin (M+1), |q - sample R.lo R.hi M j.val| ≤ 1/(M:ℝ) := by
  have hi := h.inside hq
  rw [R.set_eq] at hq
  have hm : 0 < (M:ℝ) := by exact_mod_cast hM
  let j := ⌊q*M⌋₊
  have hl : (j:ℝ) ≤ q*M := Nat.floor_le (mul_nonneg hi.1.le hm.le)
  have ht : q*M < (j:ℝ)+1 := Nat.lt_floor_add_one _
  have hj : j ≤ M := by exact_mod_cast (hl.trans (mul_le_of_le_one_left hm.le hi.2.le))
  refine ⟨⟨j,Nat.lt_succ_of_le hj⟩,?_⟩
  have hb := (div_le_iff₀ hm).mpr hl
  change |q - max (R.lo:ℝ) (min (R.hi:ℝ) ((j:ℝ)/M))| ≤ _
  rw [min_eq_right (hb.trans hq.2),abs_of_nonneg (sub_nonneg.mpr (max_le hq.1 hb))]
  refine (sub_le_sub_left (le_max_right ..) _).trans ?_
  rw [sub_div' hm.ne',div_le_div_iff_of_pos_right hm]
  linarith

end Competing
