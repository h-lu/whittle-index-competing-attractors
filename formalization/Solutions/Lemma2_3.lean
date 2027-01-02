module
public import Solutions.Optimizer.Pieces
public import Solutions.Optimizer.OrbitSlack

/-! Positive loss on non-equilibrium orbits under the periodic-points
finiteness hypothesis of Lemma 2.3. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Function
open scoped Classical
namespace Competing
open Support
variable {d : ℕ} {A : RationalArm d} {q ν : ℝ} {x y : V d} {s t : ℝ}

theorem simplex.combo (hx : simplex x) (hy : simplex y) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hst : s + t = 1) : simplex (s • x + t • y) := by
  refine ⟨fun i => add_nonneg (mul_nonneg hs (hx.1 i)) (mul_nonneg ht (hy.1 i)),?_⟩
  have h1 := hx.2
  have h2 := hy.2
  unfold mass at *
  simp only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,sum_add_distrib,
    ← mul_sum,h1,h2,mul_one,hst]

namespace RationalArm.good
theorem tight_mix (h : A.good) (hq : q ∈ Set.Icc (0:ℝ) 1)
    (hx : simplex x) (hy : simplex y) (hxt : A.real.Tight ν (z q x))
    (hyt : A.real.Tight ν (z q y)) (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s+t=1) :
    A.real.fluid q (s • x + t • y) = s • A.real.fluid q x + t • A.real.fluid q y := by
  have h0 (i a) : 0 ≤ (s • z q x + t • z q y) i a :=
    add_nonneg (mul_nonneg hs (priority_pos hx ..)) (mul_nonneg ht (priority_pos hy ..))
  have ha : ∑ i, (s • z q x + t • z q y) i true = q := by
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,sum_add_distrib,← mul_sum,
      z_quota hq hx,z_quota hq hy,← add_mul,hst,one_mul]
  have he := h.priority (hxt.combo hyt hs ht) h0 ha
  rw [marg_combo,marg_priority,marg_priority] at he
  ext i
  rw [Arm.fluid_apply,he]
  simp only [Arm.fluid_apply,PiLp.add_apply,PiLp.smul_apply,Pi.add_apply,
    Pi.smul_apply,smul_eq_mul,add_mul,mul_assoc,sum_add_distrib,← mul_sum]

theorem orbit_loss (h : A.good) (hq : q ∈ Set.Ioo (0:ℝ) 1)
    (hfin : {x | ∃ n, A.real.period q x n}.Finite) {E : Orbit d}
    (hE : A.real.orbit q E) (hne : E ≠ {A.real.equilibrium q}) :
    0 < A.real.orbitLoss q E := by
  by_contra! hl
  let p := A.real.equilibrium q
  have hp := h.equilibrium_spec hq
  obtain ⟨ν,hν⟩ := h.price hq
  have ht {y} (hy : y ∈ E) := hE.loss_le_zero_tight h.standard (Set.Ioo_subset_Icc_self hq) hν hl hy
  have hp' : A.real.Tight ν (z q p) := (hp.optimum h.standard).tight h.standard hν
  have hx : ∃ x ∈ E, x ≠ p := by
    by_contra! he
    obtain ⟨x,hx⟩ := hE.nonempty
    exact hne (eq_singleton_iff_unique_mem.mpr ⟨by change p ∈ E; rw [← he x hx]; exact hx,he⟩)
  obtain ⟨x,hx,hxp⟩ := hx
  let ray := fun u : ℝ => u • x + (1-u) • p
  have hi : Injective ray := by
    have he (u : ℝ) : ray u = u • (x-p) + p := by
      unfold ray
      rw [smul_sub,sub_smul,one_smul]
      abel
    intro r s hrs
    rw [he,he,add_left_inj] at hrs
    exact (smul_left_inj (sub_ne_zero.mpr hxp)).mp hrs
  refine (Set.Icc_infinite (zero_lt_one : (0:ℝ) < 1)).image hi.injOn (hfin.subset ?_)
  rintro _ ⟨u,hu,rfl⟩
  have hu' := sub_nonneg.mpr hu.2
  have hup : u+(1-u) = 1 := by ring
  have hit (k : ℕ) : (A.real.fluid q)^[k] (ray u) =
      u • (A.real.fluid q)^[k] x + (1-u) • p := by
    induction k with
    | zero => rfl
    | succ k ih =>
      have hk := hE.iter_mem hx k
      rw [iterate_succ_apply',ih,iterate_succ_apply',
        h.tight_mix (Set.Ioo_subset_Icc_self hq) (hE.periodic h.1 hk).1 hp.simplex
          (ht hk) hp' hu.1 hu' hup]
      exact congrArg (fun z => _ + (1-u) • z) hp.2.2.2
  have hk := hE.periodic h.1 hx
  have he := hit E.card
  rw [hk.2.2.1] at he
  exact Arm.period_of_return (hk.1.combo hp.simplex hu.1 hu' hup) hk.2.1 he

end RationalArm.good

theorem Solution.proves_lemma2_3 : Candidate.lemma2_3 := by
  intro d A h
  exact ⟨A.real.equilibrium,h.piece_equilibrium,h.piece_z,fun _ hq =>
    ⟨h.fixed_iff hq,h.optimum_iff hq,fun hp _ he => h.orbit_loss hq hp he⟩⟩

end Competing
