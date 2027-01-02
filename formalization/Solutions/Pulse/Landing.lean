module
public import Solutions.Excursion.Endpoints

/-! A single pulse followed either by Whittle or by the trigger rule
lands in the fixed ball with exponentially high probability. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter Topology Finset Real
open scoped Classical
namespace Competing
open Candidate
variable {d : ℕ} {b : Budget} {C : Construction d}

namespace Construction

def bRule (C : Construction d) (x : Cell d b) : Counts d :=
  if C.marker x then byRank b C.pulseRank x.val else whittle x

theorem bLegal (C : Construction d) (b : Budget) : Legal (C.bRule (b := b)) := by
  intro x
  rw [bRule]
  split
  · exact x.valid.byRank_feasible C.pulse_inj
  exact x.valid.wip_feasible

def bChain (C : Construction d) (hD : C.D.Stochastic) (b : Budget) :=
  Arm.kernel hD C.bRule (C.bLegal b)

theorem bWhittle (C : Construction d) (x : Cell d b) (hx : ¬C.marker x) :
    C.bRule x = whittle x := ite_eq_right hx

theorem bOther (C : Construction d) (hD : C.D.Stochastic) {x : Cell d b}
    (hx : ¬C.marker x) (f : Cell d b → ℝ) :
    (C.bChain hD b).T f x = (Arm.wChain hD b).T f x :=
  Arm.kernel_mono hD (C.bLegal b) (legalW d b) x (C.bWhittle x hx) f

theorem bHere (C : Construction d) (hD : C.D.Stochastic) {x : Cell d b}
    (hx : C.marker x) (h : Bias d) :
    (C.bChain hD b).T (Bias.grid b h) x = C.D.pushBias h x.val (byRank b C.pulseRank x.val) := by
  refine (Arm.kernel_apply hD C.bRule (C.bLegal b) h x).trans ?_
  rw [bRule,ite_eq_left hx]

end Construction

theorem Candidate.pulse.block (hp : pulse C) (hD : C.D.Stochastic) :
    ∃ (n : ℕ) (c : ℝ), 0 < c ∧ ∀ᶠ b in budgets C.J.closed, ∀ a : CountRule d b,
      ∀ ha : Legal a, (∀ i, ¬C.marker i → a i = whittle i) → ∀ x : Cell d b, C.marker x →
        (C.bChain hD b).T (((Arm.kernel hD a ha).T^n) (FinChain.miss C.base)) x ≤ b.decay c := by
  obtain ⟨_,_,j,η,hj,hη,hh⟩ := hp
  obtain ⟨r,hr,_,u,hu,ht⟩ := Arm.track hD C.J.closed (j-1) hη
  obtain ⟨v,hv,hn⟩ := Arm.kernel_noise hD C.J.closed hr
  have hc := lt_min hu hv
  refine ⟨j-1,_,half_pos hc,?_⟩
  filter_upwards [ht,hn,budgets.quota C.J.closed,budgets.absorb C.J.closed hc 2]
    with b hb hn' hq hsmall
  intro a ha hw x hx
  let z := C.D.rankedMean C.pulseRank b.alpha (Cell.pt x)
  have h0 : (C.bChain hD b).inside 1 x (Cell.near z r) (b.decay v) := by
    have hv' := hn' C.bRule (C.bLegal b) x
    rw [Construction.bRule,ite_eq_left hx,Arm.rowMean_rank hD x C.pulse_inj] at hv'
    exact hv'
  obtain ⟨_,hland,havoid⟩ := (hh _ hq).2.2 _ hx
  have hagree : agrees C.D a (j-1) z η := by
    intro k hk y hy
    apply hw y
    intro hm
    have hh' : tv ((C.D.fluid b.alpha)^[k] z) (realVec C.center) ≥ C.triggerRadius + η :=
      havoid k (by omega)
    have hy' : tv ((C.D.fluid b.alpha)^[k] z) (Cell.pt y) < η := by rw [tv_symm]; exact hy
    linarith [hm.2,tv_triangle ((C.D.fluid b.alpha)^[k] z) (Cell.pt y) (realVec C.center)]
  have hs (i : Cell d b) (hi : Cell.near z r i) :
      (Arm.kernel hD a ha).inside (j-1) i C.base (b.decay u) := by
    refine (hb a ha z hagree i hi _ le_rfl).mono ?_ le_rfl
    intro y hy
    refine ⟨y.simplex,(tv_triangle _ ((C.D.fluid b.alpha)^[j-1] z) _).trans ?_⟩
    exact (add_le_add (le_of_lt hy) le_rfl).trans ((add_comm ..).trans_le hland)
  have ht' := h0.upper (f := ((Arm.kernel hD a ha).T^(j-1)) (FinChain.miss C.base))
    (c := b.decay u) zero_le_one hs (fun i =>
      ((Arm.kernel hD a ha).pow_unit _ _).2 i |>.trans (le_add_of_nonneg_left (b.decay_pos _).le))
  rw [pow_one] at ht'
  exact ht'.trans (by linarith [b.decay_anti.antitone (min_le_left u v),
    b.decay_anti.antitone (min_le_right u v)])

end Competing
