module
public import Solutions.Capacity.Ranking

/-! The two return-time inputs. The permanent order has a common
finite deterministic landing time. The pulse policy uses the earlier
subexponential bound. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter Topology Real Finset Function
open scoped Classical
namespace Competing
open Support Candidate
variable {d : ℕ} {C : Construction d} {D : Arm d} {b : Budget} {e : ℝ}

theorem Arm.track_R (C : Construction d) (hD : C.D.Stochastic) (S : Set ℝ) (k : ℕ)
    (he : 0 < e) : ∃ c, 0 < c ∧ ∀ᶠ b in budgets S, ∀ x : Cell d b,
      (kernel hD C.rRule (C.rLegal b)).inside k x
        (Cell.near ((C.D.rankedMean C.permanentRank b.alpha)^[k] (Cell.pt x)) e)
        (b.decay c) := by
  induction k generalizing e with
  | zero =>
    exact ⟨1,one_pos,.of_forall fun b x => FinChain.inside_zero _
      (by rwa [Cell.near,iterate_zero_apply,tv_self]) (b.decay_pos _).le⟩
  | succ k ih =>
    have hl := flowL_pos d
    let r := e/2/(flowL d:ℝ)
    have hr : 0 < r := by unfold r;positivity
    obtain ⟨c,hc,hh⟩ := ih hr
    obtain ⟨u,hu,ht⟩ := kernel_noise hD S (half_pos he)
    have hv := lt_min hc hu
    refine ⟨_,half_pos hv,?_⟩
    filter_upwards [hh,ht,budgets.absorb S hv 2] with b hb hn hsmall
    intro x
    let f := C.D.rankedMean C.permanentRank b.alpha
    have h1 (i : Cell d b) (hi : Cell.near (f^[k] (Cell.pt x)) r i) :
        (kernel hD C.rRule (C.rLegal b)).inside 1 i
          (Cell.near (f^[k+1] (Cell.pt x)) e) (b.decay u) := by
      refine (hn C.rRule (C.rLegal b) i).mono ?_ le_rfl
      intro y hy
      rw [Construction.rRule,rowMean_rank hD _ C.rInj] at hy
      have h := (rank_lip hD C.permanentRank b.alpha (Cell.pt i) (f^[k] (Cell.pt x))).trans_lt
        ((lt_div_iff₀' hl).mp hi)
      rw [Cell.near,iterate_succ_apply']
      exact (tv_triangle _ (f (Cell.pt i)) _).trans_lt
        ((add_lt_add hy h).trans_eq (add_halves e))
    refine ((hb x).then_inside (b.decay_pos u).le h1).mono (fun _ hw => hw) ?_
    linarith [b.decay_anti.antitone (min_le_left c u),b.decay_anti.antitone (min_le_right c u)]

namespace FinChain.absorbing
variable {X : Type*} [Fintype X] {Q : FinChain X} {B G : X → Prop} {k : ℕ}

theorem reached (h : Q.absorbing B) (hu : ∀ i, Q.inside k i B e)
    (he : e ≤ 1/2) (i : X) : Q.duration B i ≤ 2*k := by
  obtain ⟨x,_,hx⟩ := exists_max_image univ (Q.duration B) ⟨i,mem_univ i⟩
  have ht := (hu x).upper (f := Q.duration B) (c := 0) (h.nonneg x) (fun y hy => (h.zero hy).le)
    (fun y => by simpa using hx y (mem_univ _))
  apply (hx i (mem_univ _)).trans
  linarith [drift_upper h.step x k,mul_le_mul_of_nonneg_left he (h.nonneg x)]

theorem larger (h : Q.absorbing B) (hb : ∀ i, B i → G i)
    (hu : ∀ i, Q.duration B i ≤ e) : Q.absorbing G ∧ ∀ i, Q.duration G i ≤ e := by
  obtain ⟨x,hx⟩ := h.1
  have hh : Q.absorbing G := ⟨⟨x,hb x hx⟩,h.2⟩
  refine ⟨hh,fun y => (h.subsolution (g := Q.duration G) (c := 1)
    (fun i hi => (hh.zero (hb i hi)).le)
    (fun i _ => sub_le_iff_le_add.mp (hh.step _)) y).trans ?_⟩
  rw [one_mul];exact hu _

end FinChain.absorbing

def Construction.swapLands (C : Construction d) : Prop :=
  ∃ k : ℕ, ∀ q ∈ C.J.closed, ∀ x, simplex x → (C.D.rankedMean C.permanentRank q)^[k] x = C.π

theorem Construction.swapLands.durations (hl : C.swapLands) (hg : C.arm.good)
    (hr : regions C) (he : 0 < e) :
    ∀ᶠ b in budgets C.J.closed, (Arm.kernel hg.1 C.rRule (C.rLegal b)).absorbing C.base ∧
      ∀ i, (Arm.kernel hg.1 C.rRule (C.rLegal b)).duration C.base i ≤ b.decay (-e) := by
  obtain ⟨k,hk⟩ := hl
  obtain ⟨c,hc,hh⟩ := Arm.track_R C hg.1 C.J.closed k hr.radius
  filter_upwards [hh,hr.grid,budgets.quota _,Capacity.small _ hc,
    (budgets.exponential _ he).eventually (eventually_ge_atTop (2*(k:ℝ)))]
    with b hb hv hq hs ht
  have ha : (Arm.kernel hg.1 C.rRule (C.rLegal b)).absorbing C.base :=
    ⟨hv.1,Arm.kernel_pos hg.1 hg.pos _⟩
  rw [← b.decay_neg] at ht
  refine ⟨ha,fun i => (ha.reached (k := k) (e := b.decay c) ?_ (by linarith) i).trans ht⟩
  intro j
  have hu := hb j
  rw [hk _ hq _ j.simplex] at hu
  exact hu.mono (fun _ hy => near_ball hy) le_rfl

end Competing
