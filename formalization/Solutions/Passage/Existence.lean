module
public import Solutions.Passage.Sound

/-! Non-vacuity of the numerical tests. Real limits prove termination
of the rational search and never occur as inputs to the machine. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Real Finset Filter Topology
namespace Competing

theorem small_rat (a : ℝ) {b c : ℝ} (hb : 0 < b) (hc : 0 < c) :
    ∃ r : ℚ, 0 < r ∧ (r:ℝ) ≤ c ∧ a*(r:ℝ) ≤ b := by
  have he : Tendsto (fun n => a*meshError n) atTop (𝓝 0) :=
    by simpa using meshError_tendsto.const_mul a
  obtain ⟨n,hn,hn'⟩ := ((meshError_tendsto.eventually (gt_mem_nhds hc)).and
    (he.eventually (gt_mem_nhds hb))).exists
  have eq : ((1/(n+1:ℚ):ℚ):ℝ) = meshError n := by simp [meshError]
  exact ⟨_,Rat.cast_pos.mp (eq.symm ▸ meshError_pos n),eq.trans_le (le_of_lt hn),
    by rw [eq]; exact le_of_lt hn'⟩

theorem nat_large {a : ℝ} (ha : 0 < a) (b : ℝ) : ∀ᶠ n : ℕ in atTop, b ≤ a*n := by
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_ge_atTop (b/a))] with n hn
  exact (div_le_iff₀' ha).mp hn

namespace Alg.PassPack
variable {d : ℕ} {D : Arm d} {R : Domain d}

theorem sizes (D : Arm d) {τ : ℚ} (ht : 0 < τ) (n : ℕ) :
    ∃ δ : ℚ, ∃ N : ℕ, rateTest D τ δ N ∧ (n:ℝ) ≤ ((τ/4:ℚ):ℝ)*N := by
  have hp : 0 < (τ:ℝ) := by exact_mod_cast ht
  have hu : 0 < ((τ:ℝ)/4)^2 := by positivity
  obtain ⟨δ,hδ,_,he⟩ := small_rat (D.stepMod^2) (half_pos hu) one_pos
  have hg : 0 < ((τ/4:ℚ):ℝ) := by positivity
  obtain ⟨N,hN,hm,hl,hb⟩ := ((eventually_gt_atTop (0:ℕ)).and
    ((nat_large (half_pos hu) (D.stepMod^2 * (2*d))).and
      ((nat_large hu ((4*(D.stepConstant+d+1))^2)).and (nat_large hg n)))).exists
  refine ⟨δ,N,⟨hN,by exact_mod_cast hδ,?_,hl⟩,hb⟩
  have hN' : 0 < (N:ℝ) := by exact_mod_cast hN
  have hh := (div_le_iff₀ hN').mpr hm
  rw [mul_add,← mul_div_assoc,← mul_div_assoc]
  linarith

theorem complete (hR : R.valid D) (hD : D.Stochastic) {η : ℝ} (hη : 0 < η) :
    ∃ w : PassPack, w.check D R η := by
  have hp : 0 < η/4 := by positivity
  obtain ⟨k,hk⟩ := MeshPack.complete hR hD
  obtain ⟨ε,hε,_,he⟩ := small_rat k hp one_pos
  have he' : 0 < (ε:ℝ) := by exact_mod_cast hε
  obtain ⟨r,hr,_,hs⟩ := small_rat (D.stepMod^2*2) (pow_pos he' 2) one_pos
  obtain ⟨m,hm,hm',hc⟩ := hk r hr
  obtain ⟨n,hn,hl⟩ := ((eventually_gt_atTop (0:ℕ)).and (tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (Arm.lengthBound m.k (m.B d) (m.u d) D.amp)))).exists
  have hu : 0 < m.u d := half_pos (gridRadius_pos hD.1 m.n)
  obtain ⟨τ,ht,ht',ht''⟩ := small_rat ((n:ℝ)+1) hp (lt_min one_pos (pow_pos hu 2))
  obtain ⟨δ,N,hδ,hN⟩ := sizes D ht n
  refine ⟨⟨m,ε,τ,n,N,δ⟩,hc,⟨hε,?_,?_⟩,⟨hn,hl⟩,⟨ht,?_,(le_min_iff.mp ht').2,ht''⟩,hδ,hN⟩
  · simpa only [hm',mul_assoc] using hs
  · simpa only [hm] using he
  · exact_mod_cast (le_min_iff.mp ht').1

end Alg.PassPack
end Competing
