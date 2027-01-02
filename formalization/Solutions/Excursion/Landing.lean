module
public import Solutions.Excursion.Regions

/-! Landing back in the two regions and avoidance of the fixed ball
from the costly region throughout any fixed number of dates. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Function Finset Filter Topology Real
open scoped Classical
namespace Competing
open Candidate
variable {d : ℕ} {D : Arm d} {C : Construction d} {b : Budget} {q r : ℝ} {x y : V d}

theorem Arm.iter_lip (hD : D.Stochastic) (q : ℝ) (x y : V d) (k : ℕ) :
    tv ((D.fluid q)^[k] x) ((D.fluid q)^[k] y) ≤ (flowL d:ℝ)^k * tv x y := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iterate_succ_apply',iterate_succ_apply',pow_succ',mul_assoc]
    exact (flow_lip hD q _ _).trans (mul_le_mul_of_nonneg_left ih (flowL_pos d).le)

namespace Candidate.regions
variable (h : regions C)
include h

theorem grid :
    ∀ᶠ b in budgets C.J.closed, (∃ x : Cell d b, C.base x) ∧ (∃ x : Cell d b, C.costly x) := by
  filter_upwards [budgets.quota C.J.closed,budgets.grid C.J.closed d h.radius] with b hq hb
  have hp := (h.2.2.2.1 b.alpha hq).1
  obtain ⟨i,hi⟩ := cell_in hp.1 (b := b) hb.le
  exact ⟨cell_in h.2.2.1 hb.le,i,_,hp.iter_mem 0,hi⟩

theorem later (hq : q ∈ C.J.closed) (hx : x ∈ C.A₁ q) {k : ℕ} (hk : C.time ≤ k) :
    (C.D.fluid q)^[k] x ∈ C.H q := by
  obtain ⟨y,hy,hh⟩ := hx
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Nat.add_comm,iterate_add_apply,h.lands hq hy hh]
  exact (h.site hq).iter_mem hy l

theorem margin (hD : C.D.Stochastic) :
    ∃ r : ℝ, 0 < r ∧ r ≤ C.radius ∧ ∀ q ∈ C.J.closed, ∀ x ∈ C.A₁ q,
      ∀ n : ℕ, ∀ y ∈ C.A₀, r ≤ tv y ((C.D.fluid q)^[n] x) := by
  let a := (flowL d:ℝ)^C.time
  have ha : 0 < a := pow_pos (flowL_pos d) _
  refine ⟨min C.radius (C.radius/a),lt_min h.radius (div_pos h.radius ha),
    min_le_left ..,fun q hq x hx n y hy => ?_⟩
  have hh := h.separate hq (h.stay hq hy C.time) (h.later hq hx (Nat.le_add_right C.time n))
  rw [iterate_add_apply] at hh
  exact (min_le_right ..).trans ((div_le_iff₀' ha).mpr
    (hh.le.trans (Arm.iter_lip hD q _ _ C.time)))

theorem block (ht : transfer C) (k : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ b in budgets C.J.closed, ∀ x : Cell d b,
      (C.base x → ∀ n ≤ k, C.time ≤ n →
        (Arm.wChain ht.1.1.1 b).inside n x C.base (b.decay c)) ∧
      (C.costly x → ∀ n ≤ k,
        (Arm.wChain ht.1.1.1 b).inside n x (fun y => ¬C.base y) (b.decay c) ∧
        (C.time ≤ n → (Arm.wChain ht.1.1.1 b).inside n x C.costly (b.decay c))) := by
  obtain ⟨r,hr,hr',hs⟩ := h.margin ht.1.1.1
  obtain ⟨c,hc,hh⟩ := Arm.w_track ht.1.1.1 C.J.closed k hr
  refine ⟨c,hc,?_⟩
  filter_upwards [hh,budgets.quota C.J.closed] with b hb hq
  intro i
  constructor
  · intro hi n hn hn'
    obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le hn'
    have hv := hb i _ hn
    rw [Nat.add_comm,iterate_add_apply,h.land hq hi,iterate_fixed (ht.fixed hq).2.2.2] at hv
    rw [Nat.add_comm]
    exact hv.mono (fun j hj => ⟨j.simplex,(le_of_lt hj).trans hr'⟩) le_rfl
  intro hi n hn
  refine ⟨(hb i n hn).mono (fun j hj hy => (not_lt_of_ge (hs _ hq _ hi n _ hy)) hj) le_rfl,
    fun hn' => (hb i n hn).mono (fun j hj => ?_) le_rfl⟩
  exact ⟨_,h.later hq hi hn',j.simplex,(le_of_lt hj).trans hr'⟩

theorem duration (ht : transfer C) :
    ∀ᶠ b in budgets C.J.closed, (Arm.wChain ht.1.1.1 b).absorbing C.base ∧
      (∃ i : Cell d b, C.costly i) ∧
      (∀ i : Cell d b, C.wait ht.1.1.1 i ≤ C.T₀ b) ∧
      ∃ i : Cell d b, C.wait ht.1.1.1 i = C.T₀ b := by
  filter_upwards [h.grid] with b hb
  obtain ⟨i,hi⟩ := hb.1
  obtain ⟨x,hx,hm⟩ := Construction.worst (C := C) ht.1.1.1 b
  exact ⟨Arm.absorbing ht.1.1.1 ht.1.1.pos (x := i) hi,hb.2,hm,x,hx.symm⟩

end Candidate.regions
end Competing
