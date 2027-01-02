module
public import Solutions.Passage.Continuity
public import Solutions.Recurrence.Phase

/-! Zero action along cycles, the zero minimum from a general initial
distribution, and the two domain cases of the uniform claims. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Function Filter Topology
open scoped Classical
namespace Competing
variable {d : ℕ} {D : Arm d} {q : ℝ} {x y z : V d} {E F : Orbit d} {R : Domain d}

namespace Domain

def lo : Domain d → ℚ
  | point r => r
  | band I _ => I.left

def hi : Domain d → ℚ
  | point r => r
  | band I _ => I.right

theorem set_eq (R : Domain d) : R.set = Set.Icc (R.lo:ℝ) (R.hi:ℝ) := by
  cases R with
  | point r => simp [set,lo,hi]
  | band => rfl

theorem valid.bounds (h : R.valid D) : 0 < R.lo ∧ R.lo ≤ R.hi ∧ R.hi < 1 := by
  cases R with
  | point r => exact ⟨h.1,le_rfl,h.2.1⟩
  | band => exact ⟨h.1,h.2.1,h.2.2.1⟩

theorem valid.inside (h : R.valid D) (hq : q ∈ R.set) : q ∈ Set.Ioo (0:ℝ) 1 := by
  rw [set_eq] at hq
  exact ⟨lt_of_lt_of_le (by exact_mod_cast h.bounds.1) hq.1,
    lt_of_le_of_lt hq.2 (by exact_mod_cast h.bounds.2.2)⟩

theorem valid.finite (h : R.valid D) (hq : q ∈ R.set) : D.finiteChain q := by
  cases R with
  | point r =>
    rw [show q = (r:ℝ) from hq]
    exact h.2.2
  | @band I k L =>
    exact (Set.finite_range (L.site q)).subset fun x hx => (h.2.2.2 q hq).2.1 x |>.mp hx

theorem valid.cover (h : R.valid D) : ∃ k : ℕ, ∀ q ∈ R.set,
    ∃ a : Fin k → V d, ∀ x, D.chain q x → ∃ i, x = a i := by
  cases R with
  | point r =>
    let S := {x // D.chain r x}
    let : Fintype S := Set.Finite.fintype h.2.2
    let e := Fintype.equivFin S
    refine ⟨_,fun q hq => ⟨fun i => (e.symm i).val,?_⟩⟩
    rw [show q = (r:ℝ) from hq]
    exact fun x hx => ⟨e ⟨x,hx⟩,by simp⟩
  | @band I k L =>
    refine ⟨k,fun q hq => ⟨L.site q,fun x hx => ?_⟩⟩
    obtain ⟨i,he⟩ := ((h.2.2.2 q hq).2.1 x).mp hx
    exact ⟨i,he.symm⟩

end Domain

theorem inDomain.inside (h : inDomain D q) : q ∈ Set.Ioo (0:ℝ) 1 :=
  let ⟨_,hr,hq⟩ := h
  hr.inside hq

theorem inDomain.finite (h : inDomain D q) : D.finiteChain q :=
  let ⟨_,hr,hq⟩ := h
  hr.finite hq

namespace Arm

theorem between_le (D : Arm d) (q : ℝ) (hx : x ∈ E) (hy : y ∈ F) :
    D.between q E F ≤ D.passage q x y := by
  obtain ⟨_,_,_,_,he,hl⟩ := D.between_min q ⟨_,hx⟩ ⟨_,hy⟩
  exact he.trans_le (hl _ hx _ hy)

theorem passage_iter (hD : D.Stochastic) (hP : D.positive) (q : ℝ) (hx : simplex x)
    {n : ℕ} (hn : 0 < n) : D.passage q x ((D.fluid q)^[n] x) = 0 := by
  let p := fun j => (D.fluid q)^[j] x
  have hp (j) : simplex (p j) := iter_simplex hD q hx j
  have ht := (Route.of_path D q p hn (fun j _ => hp j)).cost hD hP
  have he : D.pathSum q n p = 0 := by
    apply sum_eq_zero
    intro j _
    exact (congrArg (D.oneCost q (p j)) (iterate_succ_apply' ..)).trans
      (oneCost_fluid hD hP q (hp j))
  exact le_antisymm (ht.trans_eq he) (passage_nonneg hD hP ..)

theorem orbit.simplex (h : D.orbit q E) (hD : D.Stochastic) (hx : x ∈ E) : Competing.simplex x :=
  (h.periodic hD hx).1

theorem orbit.zero (h : D.orbit q E) (hD : D.Stochastic) (hP : D.positive)
    (hx : x ∈ E) (hy : y ∈ E) : D.passage q x y = 0 := by
  have hp := h.periodic hD hx
  rw [← h.sites_of_mem hD hx] at hy
  obtain ⟨k,_,rfl⟩ := mem_image.mp hy
  simpa only [iterate_add_apply,hp.2.2.1] using
    passage_iter hD hP q hp.1 (show 0 < k + E.card by have := hp.2.1; omega)

theorem orbit.to_eq (h : D.orbit q E) (hD : D.Stochastic) (hP : D.positive)
    (hx : Competing.simplex x) (hy : y ∈ E) : D.between q {x} E = D.passage q x y := by
  obtain ⟨a,ha,z,hz,he,hl⟩ := D.between_min q (singleton_nonempty _) h.nonempty
  obtain rfl := mem_singleton.mp ha
  rw [he]
  refine le_antisymm (hl _ ha _ hy) ?_
  simpa [h.zero hD hP hz hy] using passage_triangle hD hP q hx (h.simplex hD hz) (h.simplex hD hy)

theorem orbit.from_eq (h : D.orbit q E) (hD : D.Stochastic) (hP : D.positive)
    (hx : x ∈ E) (hy : Competing.simplex y) : D.between q E {y} = D.passage q x y := by
  obtain ⟨a,ha,z,hz,he,hl⟩ := D.between_min q h.nonempty (singleton_nonempty _)
  obtain rfl := mem_singleton.mp hz
  rw [he]
  refine le_antisymm (hl _ hx _ hz) ?_
  simpa [h.zero hD hP hx ha] using passage_triangle hD hP q (h.simplex hD hx) (h.simplex hD ha) hy

theorem orbit.between_eq (h : D.orbit q E) (h' : D.orbit q F) (hD : D.Stochastic)
    (hP : D.positive) (hx : x ∈ E) (hy : y ∈ F) : D.between q E F = D.passage q x y := by
  obtain ⟨a,ha,z,hz,he,hl⟩ := D.between_min q h.nonempty h'.nonempty
  rw [he]
  refine le_antisymm (hl _ hx _ hy) ?_
  have h₁ := passage_triangle hD hP q (h.simplex hD hx) (h.simplex hD ha) (h'.simplex hD hz)
  have h₂ := passage_triangle hD hP q (h.simplex hD hx) (h'.simplex hD hz) (h'.simplex hD hy)
  linarith [h.zero hD hP hx ha,h'.zero hD hP hz hy]

theorem finiteChain.min_zero (h : D.finiteChain q) (hD : D.Stochastic) (hP : D.positive)
    (hx : simplex x) : IsLeast {v | ∃ E, D.orbit q E ∧ v = D.between q {x} E} 0 := by
  obtain ⟨y,n,hp,ht⟩ := (h.phase hD).2 x hx
  have ho : D.orbit q (D.sites q y n) := ⟨y,n,hp,rfl⟩
  refine ⟨⟨_,ho,le_antisymm (between_nonneg hD hP ..) ?_⟩,?_⟩
  · have hh := (ht.sqrt.const_mul D.stepMod).const_mul 2
    simp only [Real.sqrt_zero,mul_zero] at hh
    refine le_of_tendsto_of_tendsto tendsto_const_nhds hh ?_
    filter_upwards [eventually_gt_atTop 0] with k hk
    have hb := passage_change hD hP q hx (iter_simplex hD q hx k) hx (iter_simplex hD q hp.1 k)
      (by rw [tv_self]; exact tv_nonneg ..) le_rfl le_rfl
    rw [ho.to_eq hD hP hx (hp.iter_mem k)]
    rw [passage_iter hD hP q hx hk,zero_sub,abs_neg] at hb
    exact (le_abs_self _).trans hb
  · rintro _ ⟨_,_,rfl⟩
    exact between_nonneg hD hP ..

end Arm
end Competing
