module
public import Solutions.Recurrence.Walk

/-! A useful uniform form of the circular-list limit argument. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Relation Filter Topology Function
open scoped Classical
namespace Competing

def meshError (n : ℕ) : ℝ := 1 / (n+1 : ℝ)

theorem meshError_pos (n : ℕ) : 0 < meshError n := by unfold meshError; positivity

theorem meshError_tendsto : Tendsto meshError atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

namespace Arm
variable {d : ℕ} {D : Arm d} {q : ℝ} {x : V d}

theorem chain_lim (hD : D.Stochastic) {u : ℕ → V d} {e : ℕ → ℝ}
    (hu : Tendsto u atTop (𝓝 x)) (he : Tendsto e atTop (𝓝 0))
    (hc : ∀ n, D.circle q (e n) (u n)) : D.chain q x := by
  have hx : simplex x := (simplex_closed d).mem_of_tendsto hu
    (.of_forall fun n => (hc n).valid)
  have ht : Tendsto (fun n => e n + (flowL d + 1 : ℝ) * tv (u n) x) atTop (𝓝 0) := by
    simpa using he.add ((tendsto_tv_self hu).const_mul (flowL d + 1 : ℝ))
  refine chain_iff_circle.mpr fun ε hε => ?_
  obtain ⟨n,hn⟩ := (ht.eventually (gt_mem_nhds hε)).exists
  exact ((hc n).move hD hx).mono (by rw [tv_symm x]; exact le_of_lt hn)

theorem enclosure (hD : D.Stochastic) (q : ℝ) {S : Set (V d)}
    (hS : IsOpen S) (h : ∀ x, D.chain q x → x ∈ S) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x, D.circle q ε x → x ∈ S := by
  by_contra! hf
  choose u hu hx using fun n => hf _ (meshError_pos n)
  obtain ⟨x,_,φ,hφ,ht⟩ := (simplex_compact d).tendsto_subseq
    (x := u) (fun n => (hu n).valid)
  have hch := chain_lim hD ht (meshError_tendsto.comp hφ.tendsto_atTop) (fun n => hu (φ n))
  obtain ⟨n,hn⟩ := (ht.eventually (hS.mem_nhds (h _ hch))).exists
  exact hx _ hn

theorem chain.prev (hx : D.chain q x) (hD : D.Stochastic) :
    ∃ y, D.chain q y ∧ D.fluid q y = x := by
  choose u hu hj using fun n => (chain_iff_circle.mp hx _ (meshError_pos n)).prev
  obtain ⟨y,_,φ,hφ,ht⟩ := (simplex_compact d).tendsto_subseq
    (x := u) (fun n => (hu n).valid)
  have he := meshError_tendsto.comp hφ.tendsto_atTop
  refine ⟨y,chain_lim hD ht he (fun n => hu (φ n)),?_⟩
  have h1 := tendsto_tv (tendsto_const_nhds (x := x)) ((D.fluid_continuous q).tendsto y |>.comp ht)
  have h0 := le_of_tendsto_of_tendsto' h1 he (fun n => (hj (φ n)).2.2)
  exact (tv_zero.mp (le_antisymm h0 (tv_nonneg _ _))).symm

theorem chain.next (hx : D.chain q x) (hD : D.Stochastic) : D.chain q (D.fluid q x) := by
  refine chain_iff_circle.mpr fun ε hε => ?_
  have hL := flowL_pos d
  have hc := chain_iff_circle.mp hx _ (div_pos hε hL)
  apply map_circular (D.fluid q) _ hc
  intro a b hab _ _
  refine ⟨fluid_simplex hD _ hab.1,fluid_simplex hD _ hab.2.1,?_⟩
  exact (flow_lip hD q _ _).trans ((le_div_iff₀' hL).mp hab.2.2)

theorem chain.back (hx : D.chain q x) (hD : D.Stochastic) (n : ℕ) :
    ∃ y, D.chain q y ∧ (D.fluid q)^[n] y = x := by
  induction n with
  | zero => exact ⟨_,hx,rfl⟩
  | succ n ih =>
    obtain ⟨y,hy,he⟩ := ih
    obtain ⟨z,hz,hz'⟩ := hy.prev hD
    exact ⟨z,hz,by rw [iterate_succ_apply,hz',he]⟩

theorem finiteChain.period (h : D.finiteChain q) (hD : D.Stochastic) (hx : D.chain q x) :
    ∃ n, D.period q x n := by
  let S := {a // D.chain q a}
  let : Fintype S := Set.Finite.fintype h
  let f : S → S := fun a => ⟨D.fluid q a,a.property.next hD⟩
  have hs : Surjective f := by
    intro a
    obtain ⟨b,hb,he⟩ := a.property.prev hD
    exact ⟨⟨_,hb⟩,Subtype.ext he⟩
  have hm : Semiconj (fun a : S => a.val) f (D.fluid q) := fun _ => rfl
  obtain ⟨n,hn,he⟩ := (Finite.injective_iff_surjective.mpr hs).mem_periodicPts (⟨x,hx⟩ : S)
  apply period_of_return hx.1 hn
  exact (hm.iterate_right n ⟨x,hx⟩).symm.trans (congrArg Subtype.val he)

end Arm
end Competing
