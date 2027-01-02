module
public import Solutions.Capacity.Scale

/-! The hard optimum is sandwiched by the selector lower bound and
the feasible permanent policy. The trigger policy has its own upper bound. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter Topology Real
namespace Competing.Capacity
open Candidate
variable {d : ℕ} {C : Construction d} {b : Budget} {e : ℝ}

namespace Bounds

theorem rough (h : Bounds C b e) (ht : b.decay e ≤ 1/8) (hc : 0 ≤ mainTerm C b)
    (ι : Initial d b) :
    mainTerm C b / 2 ≤ C.Vstar - C.D.hard b ι ∧ C.Vstar - C.permanent b ι ≤ 2*mainTerm C b := by
  constructor <;> linarith [h.low ι,h.high ι,mul_le_mul_of_nonneg_right ht hc]

theorem all (h : Bounds C b e) (hD : C.D.Stochastic)
    (hb : ∀ ι, C.Vstar - C.VB b ι ≤ (1+4*b.decay e)*mainTerm C b)
    (ι : Initial d b) (v) (hv : v ∈ ({C.D.hard b ι,C.permanent b ι,C.VB b ι} : Set ℝ)) :
    relative (4*exp (-e*b.N)) (C.Vstar-v) (C.cheapest*C.shortage b) := by
  have h1 := h.low ι
  have h2 := h.high ι
  have h3 : C.VB b ι ≤ C.D.hard b ι := Arm.upper_le_hard hD C.triggered ι
  rw [b.exp_eq,relative,abs_le]
  change -(_ * mainTerm C b) ≤ _ - mainTerm C b ∧ _ - mainTerm C b ≤ _ * mainTerm C b
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hv
  rcases hv with rfl|rfl|rfl <;> constructor <;> linarith [h.order ι,hb ι]

end Bounds

theorem small (S : Set ℝ) (he : 0 < e) :
    ∀ᶠ b in budgets S, b.decay e ≤ 1/8 :=
  ((budgets.decay S he).eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/8))).mono
    (fun _ hb => le_of_lt hb)

theorem permanent (hp : prices C) (hj : C.J.nontrivial) (he : 0 < e)
    (hh : ∀ᶠ b in budgets C.J.closed, Bounds C b e) :
    ∃ c, permanentComparison C C.J.closed C.Vstar c := by
  obtain ⟨c,M,hc,hM,hb⟩ := hp.main_exp hj
  refine ⟨c,hp.1.2.2,hc,M,hM,uniformLarge_iff.mpr ?_⟩
  filter_upwards [hb,hh,small _ he] with b ha hv hs
  intro ι
  have h := hv.rough hs (by linarith [ha.1,b.decay_pos M]) ι
  rw [b.exp_eq,b.exp_eq]
  exact ⟨ha.1.trans h.1,hv.order ι,h.2.trans ha.2⟩

theorem hard (hD : C.D.Stochastic) (hp : prices C) (hj : C.J.nontrivial)
    (hi : C.I.closed ⊆ C.J.closed) (he : 0 < e)
    (hh : ∀ᶠ b in budgets C.I.closed, Bounds C b e ∧
      ∀ ι, C.Vstar - C.VB b ι ≤ (1+4*b.decay e)*mainTerm C b) : hardCost C := by
  obtain ⟨l,u,hl,hu,hb⟩ := hp.main_order hj
  refine ⟨⟨e,4,he,by norm_num,uniformLarge_iff.mpr
    (hh.mono fun _ h => h.1.all hD h.2)⟩,l/2,2*u,half_pos hl,by positivity,uniformLarge_iff.mpr ?_⟩
  filter_upwards [hh,small _ he,budgets.quota _] with b hv hs hq
  intro ι
  obtain ⟨hx,hy⟩ := hb b (hi hq)
  obtain ⟨h1,h2⟩ := hv.1.rough hs ((mul_pos hl (C.capScale_pos b)).le.trans hx) ι
  constructor <;> linarith [hv.1.order ι]

end Competing.Capacity
