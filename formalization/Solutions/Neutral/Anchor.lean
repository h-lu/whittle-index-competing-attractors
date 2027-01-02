module
public import Solutions.Neutral.Local

/-! Consequences on a whole band with a common neutral split. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Function
open scoped Classical
namespace Competing
open Support
variable {d : ℕ} {q ρ : ℝ} {x : V d} {C : Construction d} {b b' : Budget}
  {m : Counts d} {Q : FinChain (State d)} {n : ℕ}

structure Anchor (C : Construction d) (Q : FinChain (State d)) (n : ℕ) (ρ : ℝ) : Prop where
  good : C.arm.good
  zero : C.D.index C.D₀ = 0
  rows : C.basic Q
  simplex : Competing.simplex C.π
  full : ∀ i, 0 < C.π i
  fixed : Q.forward C.π = C.π
  minor : Q.minor ρ
  weak : ρ ≤ 1
  length : 0 < n
  reset : ∀ i j, (Q.mat^n) i j = C.π j
  band : C.J.nontrivial
  radius : 0 < C.radius
  margins : ∀ q ∈ C.J.closed, before C.π C.D₀ + C.radius < q ∧ q + C.radius < C.a

namespace Anchor
variable (h : Anchor C Q n ρ)
include h

theorem rad : 0 < (C.radius:ℝ) := Rat.cast_pos.mpr h.radius

theorem here : C.π ∈ C.A₀ := ⟨h.simplex,by rw [tv_self];exact h.rad.le⟩

theorem split (hq : q ∈ C.J.closed) (hx : x ∈ C.A₀) : splitAt q x C.D₀ := by
  obtain ⟨hl,hu⟩ := h.margins q hq
  have hv : before x C.D₀ - before C.π C.D₀ ≤ tv x C.π := hx.1.part h.simplex _
  have ht : C.a - through x C.D₀ ≤ tv x C.π := by
    rw [tv_symm]
    exact h.simplex.through_tv hx.1 _
  exact (split_iff hx.1).mpr ⟨by linarith [hx.2],by linarith [hx.2]⟩

theorem tight (hq : q ∈ C.J.closed) (hx : x ∈ C.A₀) : C.D.Tight 0 (z q x) :=
  Construction.tight h.good h.zero hx.1 (h.split hq hx)

theorem mean (hq : q ∈ C.J.closed) (hx : x ∈ C.A₀) : C.D.fluid q x = Q.forward x :=
  h.rows.mean hx.1 (h.tight hq hx)

theorem stay (hq : q ∈ C.J.closed) (hx : x ∈ C.A₀) : C.D.fluid q x ∈ C.A₀ := by
  refine ⟨Arm.fluid_simplex h.good.1 q hx.1,?_⟩
  have hh := h.minor.contract hx.1 h.simplex
  rw [h.fixed] at hh
  rw [h.mean hq hx]
  exact hh.trans ((mul_le_of_le_one_left (tv_nonneg ..) h.weak).trans hx.2)

theorem trajectory (hq : q ∈ C.J.closed) (hx : x ∈ C.A₀) (k : ℕ) :
    (C.D.fluid q)^[k] x ∈ C.A₀ ∧ (C.D.fluid q)^[k] x = (Q.forward^k) x := by
  induction k with
  | zero => exact ⟨hx,rfl⟩
  | succ k ih =>
    rw [iterate_succ_apply',pow_succ',mul_apply_eq_comp,h.mean hq ih.1,ih.2]
    rw [← ih.2,← h.mean hq ih.1]
    exact ⟨h.stay hq ih.1,rfl⟩

theorem fixed_point (hq : q ∈ C.J.closed) : C.D.Fixed q C.π :=
  ⟨(h.band.inside01 hq).1,(h.band.inside01 hq).2,h.simplex,(h.mean hq h.here).trans h.fixed⟩

theorem landing (hq : q ∈ C.J.closed) (hx : x ∈ C.A₀) {k : ℕ} (hk : n ≤ k) :
    (C.D.fluid q)^[k] x = C.π := by
  have hh := (h.trajectory hq hx n).2.trans (FinChain.forward_reset h.reset hx.1)
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Nat.add_comm,iterate_add_apply,hh,iterate_fixed (h.fixed_point hq).2.2.2]

theorem count (he : b.N = b'.N) (hb : b.alpha ∈ C.J.closed) (hb' : b'.alpha ∈ C.J.closed)
    (m) (hm : ValidCounts b m) (hx : proportions b m ∈ C.A₀) (y) :
    C.D.countStep m (wCounts b m) y = C.D.countStep m (wCounts b' m) y :=
  h.rows.count he hm (h.tight hb hx) (h.tight hb' hx) y

theorem gain (hq : q ∈ C.J.closed) : C.D.relaxed q = (C.D.gh 0).1 := by
  have he := (h.fixed_point hq).lp
  simpa using (Arm.dual_optimum h.good.1 h.good.standard.2.1 he 0
    ((he.zero_slack h.good.1 h.good.standard.2.1 0).mpr (h.tight hq h.here))).2

theorem value : (C.D.gh 0).1 = C.Vstar :=
  (h.gain (q := C.J.left) ⟨le_rfl,by exact_mod_cast h.band.2.1.le⟩).symm

theorem supports (hq : q ∈ C.J.closed) : C.D.supporting q 0 := by
  intro u hu
  rw [h.gain hq,zero_mul,add_zero]
  simpa using Arm.dual_bound h.good.1 h.good.standard.2.1 hu 0

theorem uniqueness (hq : q ∈ C.J.closed) :
    (∀ w, optimum C.D q w ↔ w = z q C.π) ∧ C.D.relaxed q = C.Vstar ∧
    (∀ x, C.D.Fixed q x ↔ x = C.π) ∧ (∃! i, splitAt q C.π i) := by
  have hq' := h.band.inside01 hq
  have he := (h.good.fixed_iff hq' C.π).mp (h.fixed_point hq)
  have hs := h.split hq h.here
  refine ⟨fun w => (h.good.optimum_iff hq' w).trans (by rw [he]),(h.gain hq).trans h.value,
    fun x => (h.good.fixed_iff hq' x).trans (by rw [he]),C.D₀,hs,?_⟩
  intro i hi
  exact Arm.partial_unique h.simplex ⟨hi.2,sub_pos.mp hi.1⟩ ⟨hs.2,sub_pos.mp hs.1⟩

end Anchor
end Competing
