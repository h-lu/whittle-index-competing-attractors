module
public import Solutions.Finite

/-! Basic finite orbits and their invariant counting measures. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Function
open scoped Classical
namespace Competing.Arm
variable {d : ℕ} {D : Arm d} {q : ℝ} {E : Orbit d} {x y : V d} {n : ℕ}

theorem iter_simplex (hD : D.Stochastic) (q : ℝ) (hx : simplex x) (k : ℕ) :
    simplex ((D.fluid q)^[k] x) := by
  induction k with
  | zero => exact hx
  | succ _ ih =>
    rw [iterate_succ_apply']
    exact fluid_simplex hD q ih

theorem period_iff : D.period q x n ↔
    simplex x ∧ 0 < n ∧ minimalPeriod (D.fluid q) x = n := by
  constructor
  · rintro ⟨hx,hn,he,hs⟩
    have hp : IsPeriodicPt (D.fluid q) n x := he
    exact ⟨hx,hn,le_antisymm (hp.minimalPeriod_le hn) (le_of_not_gt fun h =>
      hs _ (hp.minimalPeriod_pos hn) h iterate_minimalPeriod)⟩
  · rintro ⟨hx,hn,rfl⟩
    exact ⟨hx,hn,iterate_minimalPeriod,fun m hm hlt he =>
      hlt.not_ge (IsPeriodicPt.minimalPeriod_le hm he)⟩

theorem period_of_return (hx : simplex x) (hn : 0 < n) (he : (D.fluid q)^[n] x = x) :
    ∃ m, D.period q x m :=
  ⟨_,period_iff.mpr ⟨hx,IsPeriodicPt.minimalPeriod_pos hn he,rfl⟩⟩

theorem period.iter_mem (hx : D.period q x n) (k : ℕ) :
    (D.fluid q)^[k] x ∈ D.sites q x n := by
  have h := (period_iff.mp hx).2.2
  exact mem_image.mpr ⟨k % n,mem_range.mpr (Nat.mod_lt k hx.2.1),
    by rw [← h]; exact iterate_mod_minimalPeriod_eq⟩

theorem period.card (hx : D.period q x n) : (D.sites q x n).card = n := by
  refine (card_image_of_injOn ?_).trans (card_range _)
  apply iterate_injOn_Iio_minimalPeriod.mono
  intro k hk
  rw [Set.mem_Iio,(period_iff.mp hx).2.2]
  exact mem_range.mp hk

theorem period.on_sites (hx : D.period q x n) (hD : D.Stochastic) (hy : y ∈ D.sites q x n) :
    D.period q y n := by
  obtain ⟨k,_,rfl⟩ := mem_image.mp hy
  have hp : x ∈ periodicPts (D.fluid q) := ⟨n,hx.2.1,hx.2.2.1⟩
  exact period_iff.mpr ⟨iter_simplex hD q hx.1 k,hx.2.1,
    (minimalPeriod_apply_iterate hp _).trans (period_iff.mp hx).2.2⟩

theorem orbit.nonempty (h : D.orbit q E) : E.Nonempty := by
  obtain ⟨x,n,hx,rfl⟩ := h
  exact ⟨_,hx.iter_mem 0⟩

theorem orbit.periodic (h : D.orbit q E) (hD : D.Stochastic) (hx : x ∈ E) :
    D.period q x E.card := by
  obtain ⟨_,_,hy,rfl⟩ := h
  rw [hy.card]
  exact hy.on_sites hD hx

theorem orbit.step_mem (h : D.orbit q E) (hx : x ∈ E) : D.fluid q x ∈ E := by
  obtain ⟨_,_,hy,rfl⟩ := h
  obtain ⟨k,_,rfl⟩ := mem_image.mp hx
  simpa only [iterate_succ_apply'] using hy.iter_mem (k+1)

theorem orbit.iter_mem (h : D.orbit q E) (hx : x ∈ E) (k : ℕ) :
    (D.fluid q)^[k] x ∈ E := by
  induction k with
  | zero => exact hx
  | succ _ ih => rw [iterate_succ_apply']; exact h.step_mem ih

theorem orbit.sites_of_mem (h : D.orbit q E) (hD : D.Stochastic) (hx : x ∈ E) :
    D.sites q x E.card = E := by
  apply eq_of_subset_of_card_le _ (h.periodic hD hx).card.ge
  intro y hy
  obtain ⟨k,_,rfl⟩ := mem_image.mp hy
  exact h.iter_mem hx k

theorem orbit.sum_shift (h : D.orbit q E) (hD : D.Stochastic) (r : V d → ℝ) :
    ∑ x ∈ E, r (D.fluid q x) = ∑ x ∈ E, r x := by
  have hp := card_pos.mpr h.nonempty
  have hinj : Set.InjOn (D.fluid q) ↑E := by
    intro x hx y hy hxy
    have ht := congrArg ((D.fluid q)^[E.card - 1]) hxy
    rw [← iterate_succ_apply, ← iterate_succ_apply, show (E.card - 1).succ = E.card by omega,
      (h.periodic hD hx).2.2.1,(h.periodic hD hy).2.2.1] at ht
    exact ht
  exact sum_nbij _ (fun _ => h.step_mem) hinj
    (surjOn_of_injOn_of_card_le _ (fun _ => h.step_mem) hinj le_rfl) (fun _ _ => rfl)

theorem Fixed.period (hx : D.Fixed q x) : D.period q x 1 :=
  ⟨hx.simplex,one_pos,hx.2.2.2,fun m hm hlt => by omega⟩

theorem Fixed.orbit (hx : D.Fixed q x) : D.orbit q {x} :=
  ⟨x,1,hx.period,by simp [sites,range_one]⟩

theorem period.chain (hx : D.period q x n) (hD : D.Stochastic) : D.chain q x := by
  refine ⟨hx.1,fun ε hε => ⟨n,fun k => (D.fluid q)^[k] x,hx.2.1,rfl,
    hx.2.2.1,fun k _ => ⟨iter_simplex hD _ hx.1 k,?_⟩⟩⟩
  simpa [iterate_succ_apply',tv] using hε.le

end Competing.Arm
