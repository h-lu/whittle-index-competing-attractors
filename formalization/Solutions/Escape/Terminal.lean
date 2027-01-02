module
public import Solutions.Rates.Zeros

/-! Among the zero-action successors in the finite recurrent set,
choose a point with a minimal number of such successors. All its
zero-action successors, even in the full simplex, are recurrent. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter Topology Function
namespace Competing.Arm
variable {d : ℕ} {D : Arm d} {q : ℝ} {x y z : V d}


def Terminal (D : Arm d) (q : ℝ) (x : V d) :=
  D.chain q x ∧ ∀ y, simplex y → D.passage q x y = 0 → D.chain q y

def reachable (D : Arm d) (q : ℝ) (x : V d) :=
  {y | D.chain q y ∧ D.passage q x y = 0}

variable (hf : D.finiteChain q) (hD : D.Stochastic) (hP : D.positive)
include hD hP

theorem cost_trans (hx : simplex x) (hy : simplex y) (hz : simplex z)
    (hxy : D.passage q x y = 0) (hyz : D.passage q y z = 0) :
    D.passage q x z = 0 :=
  le_antisymm ((passage_triangle hD hP q hx hy hz).trans_eq (by rw [hxy,hyz,zero_add]))
    (passage_nonneg hD hP ..)

theorem Terminal.next (hx : D.Terminal q x) : D.Terminal q (D.fluid q x) :=
  ⟨hx.1.next hD, fun z hz h => hx.2 z hz
    (cost_trans hD hP hx.1.1 (fluid_simplex hD _ hx.1.1) hz
      (passage_iter hD hP q hx.1.1 (n := 1) one_pos) h)⟩

theorem Terminal.iter (hx : D.Terminal q x) (n) : D.Terminal q ((D.fluid q)^[n] x) := by
  induction n with
  | zero => exact hx
  | succ n ih => rw [iterate_succ_apply'];exact ih.next hD hP

include hf
theorem finiteChain.some_free (hx : simplex x) : (D.reachable q x).Nonempty := by
  obtain ⟨E,hE,he⟩ := (hf.min_zero hD hP hx).1
  obtain ⟨y,hy⟩ := hE.nonempty
  exact ⟨y,(hE.periodic hD hy).chain hD,(hE.to_eq hD hP hx hy).symm.trans he.symm⟩

theorem finiteChain.terminal (hx : simplex x) :
    ∃ y, D.Terminal q y ∧ D.passage q x y = 0 := by
  have hfin (u) : (D.reachable q u).Finite := Set.Finite.subset hf (fun _ h => h.1)
  obtain ⟨y,⟨hy,hxy⟩,hmin⟩ := finite_min (hfin x) (hf.some_free hD hP hx)
    (fun z => ((D.reachable q z).ncard:ℝ))
  refine ⟨y,⟨hy,fun u hu hyu => ?_⟩,hxy⟩
  obtain ⟨z,hz,huz⟩ := hf.some_free hD hP hu
  have hyz := cost_trans hD hP hy.1 hu hz.1 hyu huz
  have hzx : z ∈ D.reachable q x :=
    ⟨hz,cost_trans hD hP hx hy.1 hz.1 hxy hyz⟩
  have hsub : D.reachable q z ⊆ D.reachable q y := fun w hw =>
    ⟨hw.1,cost_trans hD hP hy.1 hz.1 hw.1.1 hyz hw.2⟩
  have hle : (D.reachable q y).ncard ≤ (D.reachable q z).ncard := by
    exact_mod_cast hmin.2 (show ((D.reachable q z).ncard:ℝ) ∈ _ from ⟨z,hzx,rfl⟩)
  have he := Set.eq_of_subset_of_ncard_le hsub hle (hfin y)
  obtain ⟨_,hp⟩ := hf.period hD hy
  have hyy := passage_iter hD hP q hy.1 hp.2.1
  rw [hp.2.2.1] at hyy
  have hzy : y ∈ D.reachable q z := by rw [he];exact ⟨hy,hyy⟩
  have huy := cost_trans hD hP hu hz.1 hy.1 huz hzy.2
  exact chain_iff_circle.mpr fun e h =>
    (passage_walk hD hP hu hy.1 huy h).trans (passage_walk hD hP hy.1 hu hyu h)

end Competing.Arm
