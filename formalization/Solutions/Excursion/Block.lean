module
public import Solutions.Excursion.Cycle

/-! Make the bounded initial transient small per date by choosing a long
but fixed block. The quota and grid size play no role in its choice. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter Topology Finset Real
open scoped Classical
namespace Competing
variable {d : ℕ} {C : Construction d} {ε : ℝ}

theorem FinChain.pow_abs {X : Type*} [Fintype X] (Q : FinChain X)
    {f : X → ℝ} {K : ℝ} (hf : ∀ x, |f x| ≤ K) (n : ℕ) (x : X) :
    |(Q.T^n) f x| ≤ K :=
  abs_le.mpr ⟨(congrFun (Q.pow_const n (-K)) x).symm.trans_le
      (Q.pow_mono (f := fun _ => -K) (fun i => (abs_le.mp (hf i)).1) n x),
    (Q.pow_mono (g := fun _ => K) (fun i => (abs_le.mp (hf i)).2) n x).trans_eq
      (congrFun (Q.pow_const n K) x)⟩

namespace Candidate.regions

theorem drift (hr : regions C) (ht : transfer C) (hp : prices C) (he : 0 < ε) :
    ∃ k : ℕ, C.time ≤ k ∧ ∀ᶠ b in budgets C.J.closed, ∀ (ι : Initial d b) h,
      C.poisson ι h → ∀ x : Cell d b, C.costly x →
      |C.corrected ht.1.1.1 ι h x - ((C.stop ht.1.1.1 b).T^k) (C.corrected ht.1.1.1 ι h) x|
        ≤ k*ε := by
  obtain ⟨m,hm⟩ := exists_nat_gt (C.time*C.K/(ε/2))
  have hL : (1:ℝ) ≤ C.L := by exact_mod_cast ht.1.2.2.2.1
  have hm' := (div_lt_iff₀ (half_pos he)).mp hm
  have hm'' : C.time*C.K ≤ (C.L*m:ℝ)*(ε/2) :=
    hm'.le.trans (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (by positivity) hL) (half_pos he).le)
  let k := C.time + C.L*m
  refine ⟨k,Nat.le_add_right ..,?_⟩
  filter_upwards [hr.duration ht,hr.approximate ht k (half_pos he),budgets.quota C.J.closed]
    with b hv hb hq
  intro ι h hh x hx
  let Q := C.stop ht.1.1.1 b
  let f := fun j : ℕ => (Q.T^j) C.localCost x
  let g := fun j : ℕ => C.D.residualAt b.alpha 0
    ((C.D.fluid b.alpha)^[C.time+j] (Cell.pt x)) - C.cycleCost
  rw [← FinChain.telescope,hh.correct _ hv.1]
  change |∑ j ∈ range (C.time+C.L*m), f j| ≤ _
  have h₀ : |∑ j ∈ range C.time, f j| ≤ C.time*C.K :=
    (abs_sum_le_sum_abs ..).trans ((sum_le_sum (g := fun _ => C.K)
      fun j _ => Q.pow_abs (Construction.localCost_bound ht) j x).trans_eq (by simp))
  have h₁ : |∑ j ∈ range (C.L*m), f (C.time+j)| ≤ (C.L*m:ℝ)*(ε/2) := by
    have hg : ∑ j ∈ range (C.L*m), g j = 0 := hr.cycle_zero ht hp hq hx m
    rw [← sub_zero (∑ j ∈ range (C.L*m), f (C.time+j)),← hg,← sum_sub_distrib]
    exact (abs_sum_le_sum_abs ..).trans ((sum_le_sum (g := fun _ => ε/2)
      fun j hj => hb x hx (C.time+j) (Nat.add_le_add_left (mem_range.mp hj).le _)).trans_eq
      (by simp))
  rw [sum_range_add]
  refine (abs_add_le ..).trans ((add_le_add h₀ h₁).trans ?_)
  simp only [k,Nat.cast_add,Nat.cast_mul]
  linarith [mul_nonneg (Nat.cast_nonneg C.time) he.le]

theorem stopping (hr : regions C) (ht : transfer C) {k : ℕ} (hk : C.time ≤ k) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ b in budgets C.J.closed, ∀ x : Cell d b, C.costly x →
      (C.stop ht.1.1.1 b).inside k x C.costly (b.decay c) ∧
      (k:ℝ)/2 ≤ C.wait ht.1.1.1 x - ((C.stop ht.1.1.1 b).T^k) (C.wait ht.1.1.1) x := by
  obtain ⟨c,hc,hh⟩ := hr.stopped_track ht k hr.radius
  refine ⟨c,hc,?_⟩
  filter_upwards [hr.duration ht,hh,budgets.quota C.J.closed,
    (budgets.decay C.J.closed hc).eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))]
    with b hv hb hq he
  intro x hx
  refine ⟨(hb x hx k le_rfl).mono (fun i hi =>
    ⟨_,hr.later hq hx hk,near_ball hi.2⟩) le_rfl,?_⟩
  rw [← FinChain.telescope]
  have hw : (C.wait ht.1.1.1 : Cell d b → ℝ) -
      (C.stop ht.1.1.1 b).T (C.wait ht.1.1.1) = FinChain.miss C.base :=
    funext hv.1.stopped_drift
  rw [hw]
  refine le_trans (b := ∑ _j ∈ range k, (1/2:ℝ)) (by simp;linarith)
    (sum_le_sum fun j hj => ?_)
  have hl := (hb x hx j (mem_range.mp hj).le).lower (f := FinChain.miss C.base)
    (c := 1) zero_le_one (fun i hi => by simp [FinChain.miss,hi.1])
    (fun i => by rw [sub_self];exact (FinChain.miss_unit C.base).1 i)
  linarith

end Candidate.regions
end Competing
