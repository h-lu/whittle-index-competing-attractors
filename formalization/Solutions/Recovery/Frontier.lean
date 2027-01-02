module
public import Solutions.Recovery.Average

/-! Frontier at both endpoints and the global upper supporting line. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Filter Topology
open scoped Classical
namespace Competing
open Candidate
variable {d : ℕ} {D : Arm d} {b : Budget} {C : Construction d}
  {ι : Initial d b} {h : Bias d} {c δ : ℝ}

namespace Arm
def gains (D : Arm d) (ι : Initial d b) (δ : ℝ) :=
  {u | ∃ σ : Policy d b, D.frequency σ ι ≤ δ ∧ u = D.upper σ ι - D.wValue b ι}

theorem gains_zero (hD : D.Stochastic) (ι : Initial d b) (hδ : 0 ≤ δ) :
    0 ∈ D.gains ι δ := ⟨wip,(wip_frequency hD ι).trans_le hδ,(sub_self _).symm⟩

theorem gains_cap (hD : D.Stochastic) (ι : Initial d b) (δ : ℝ) :
    D.gap b ι ∈ upperBounds (D.gains ι δ) := by
  rintro _ ⟨σ,_,rfl⟩
  exact sub_le_sub (upper_le_hard hD σ ι) le_rfl

theorem gain_le (hD : D.Stochastic) {σ : Policy d b} (hf : D.frequency σ ι ≤ δ) :
    D.upper σ ι - D.wValue b ι ≤ D.frontier b ι δ :=
  le_csSup (s := D.gains ι δ) ⟨_,gains_cap hD ι δ⟩ ⟨σ,hf,rfl⟩

theorem frontier_cap (hD : D.Stochastic) (ι : Initial d b) (hδ : 0 ≤ δ) :
    0 ≤ D.frontier b ι δ ∧ D.frontier b ι δ ≤ D.gap b ι :=
  ⟨le_csSup (s := D.gains ι δ) ⟨_,gains_cap hD ι δ⟩ (gains_zero hD ι hδ),
    csSup_le ⟨_,gains_zero hD ι hδ⟩ (gains_cap hD ι δ)⟩

theorem frontier_one (hD : D.Stochastic) (ι : Initial d b) :
    D.frontier b ι 1 = D.gap b ι := by
  refine le_antisymm (frontier_cap hD ι zero_le_one).2 (sub_le_iff_le_add.mpr ?_)
  let : Nonempty (Policy d b) := ⟨wip⟩
  exact ciSup_le fun σ => sub_le_iff_le_add.mp (gain_le hD (frequency_range hD σ ι).2)

end Arm

namespace Construction

def advantages (C : Construction d) (ι : Initial d b) (h : Bias d) :=
  {v | ∃ x a, Feasible b x a ∧ C.advantage ι h x a = v}

theorem advantage_max (C : Construction d) (ι : Initial d b) (h : Bias d) :
    ∃ M, IsGreatest (C.advantages ι h) M := by
  let f := fun z : Counts d × Counts d => C.advantage ι h z.1 z.2
  let x : Pop d b := fun _ => C.D₀
  have hn : (pairSet d b).Nonempty :=
    ⟨(counts x,wCounts b (counts x)),mem_pairSet.mpr (counts_valid x).wip_feasible⟩
  obtain ⟨z,hz,hm⟩ := exists_max_image _ f hn
  refine ⟨_,⟨⟨_,_,mem_pairSet.mp hz,rfl⟩,?_⟩⟩
  rintro _ ⟨x,a,ha,rfl⟩
  exact hm (x,a) (mem_pairSet.mpr ha)

theorem poisson.max_nonneg (hp : C.poisson ι h) (hc : IsGreatest (C.advantages ι h) c) :
    0 ≤ c := by
  let x : Pop d b := fun _ => C.D₀
  exact hc.2 ⟨_,_,(counts_valid x).wip_feasible,hp.2.1 _ (counts_valid x)⟩

theorem poisson.gain_upper (hp : C.poisson ι h) (ha : C.arm.good) (hr : prices C)
    (hc : 0 ≤ c) (hv : ∀ x a, Feasible b x a → C.advantage ι h x a ≤ c)
    (σ : Policy d b) :
    C.D.upper σ ι - C.D.wValue b ι ≤ C.D.frequency σ ι * c := by
  rw [performance_eq ha hr ι h,← Arm.frequency_mul ha.1 σ ι hc]
  apply Arm.average_limit_mono ha.1
  intro p x a _
  unfold changed
  split
  · simpa using hv _ _ (move_feasible x a)
  next hh =>
    have hh' : activeCounts x a = wCounts b (counts x) := not_not.mp hh
    rw [hh',hp.2.1 _ (counts_valid x),zero_mul]

theorem poisson.gain_lower (hp : C.poisson ι h) (ha : C.arm.good) (hr : prices C)
    (hc : 0 ≤ c) (σ : Policy d b) (hv : ∀ p x, ∀ a ∈ (σ p x).support, intervention x a →
      c ≤ C.advantage ι h (counts x) (activeCounts x a)) :
    C.D.frequency σ ι * c ≤ C.D.upper σ ι - C.D.wValue b ι := by
  rw [performance_eq ha hr ι h,← Arm.frequency_mul ha.1 σ ι hc]
  apply Arm.average_limit_mono ha.1
  intro p x a hh
  unfold changed
  split
  next he => simpa using hv p x a hh he
  next he =>
    have hh' : activeCounts x a = wCounts b (counts x) := not_not.mp he
    rw [hh',hp.2.1 _ (counts_valid x),zero_mul]

theorem poisson.frontier_upper (hp : C.poisson ι h) (ha : C.arm.good) (hr : prices C)
    (hc : 0 ≤ c) (hv : ∀ x a, Feasible b x a → C.advantage ι h x a ≤ c)
    (hδ : 0 ≤ δ) : C.D.frontier b ι δ ≤ δ * c := by
  refine csSup_le (s := C.D.gains ι δ) ⟨_,Arm.gains_zero ha.1 ι hδ⟩ ?_
  rintro _ ⟨σ,hs,rfl⟩
  exact (hp.gain_upper ha hr hc hv σ).trans (mul_le_mul_of_nonneg_right hs hc)

end Construction

theorem Candidate.prices.endpoints (hr : prices C) (ha : C.arm.good) : Candidate.endpoints C := by
  intro b _ ι
  obtain ⟨h,hp,_⟩ := Construction.poisson_exists ha hr ι
  obtain ⟨c,hc⟩ := C.advantage_max ι h
  have hu := hp.frontier_upper ha hr (hp.max_nonneg hc) (fun x a hx => hc.2 ⟨_,_,hx,rfl⟩)
    (le_refl 0)
  exact ⟨le_antisymm (hu.trans_eq (zero_mul _)) (Arm.frontier_cap ha.1 ι le_rfl).1,
    Arm.frontier_one ha.1 ι⟩

end Competing
