module
public import Solutions.Recurrence.Closure

/-! Convergence to a cycle with a single choice of the phase at date zero. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Relation Filter Function Topology
open scoped Classical
namespace Competing
variable {d : ℕ} {D : Arm d} {q : ℝ} {x y : V d}

theorem finite_sep {S : Set (V d)} (hs : S.Finite) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ a ∈ S, ∀ b ∈ S, a ≠ b → δ < tv a b := by
  have h : ∀ᶠ n in atTop, ∀ a ∈ S, ∀ b ∈ S, a ≠ b → meshError n < tv a b := by
    refine hs.eventually_all.mpr fun a _ => hs.eventually_all.mpr fun b _ => ?_
    by_cases hab : a = b
    · simp [hab]
    exact (meshError_tendsto.eventually (gt_mem_nhds (tv_pos hab))).mono fun n hn _ => hn
  obtain ⟨n,hn⟩ := h.exists
  exact ⟨_,meshError_pos n,hn⟩

namespace Arm

theorem orbit_walk (hD : D.Stochastic) (q : ℝ) (hx : simplex x) {n : ℕ}
    (hn : 0 < n) (hy : simplex y) {ε : ℝ} (he : tv y ((D.fluid q)^[n] x) ≤ ε) :
    TransGen (D.jump q ε) x y := by
  have he' := (tv_nonneg ..).trans he
  induction n generalizing x with
  | zero => omega
  | succ n ih =>
    rw [iterate_succ_apply] at he
    by_cases ht : n = 0
    · subst n; exact .single ⟨hx,hy,he⟩
    have h1 := fluid_simplex hD q hx
    exact .head ⟨hx,h1,by simpa using he'⟩ (ih h1 (by omega) he)

theorem cluster_chain (hD : D.Stochastic) (hx : simplex x)
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    (h : Tendsto (fun n => (D.fluid q)^[φ n] x) atTop (𝓝 y)) : D.chain q y := by
  let u := fun n => (D.fluid q)^[φ n] x
  have hu (n : ℕ) : simplex (u n) := iter_simplex hD _ hx _
  have hy : simplex y := (simplex_closed d).mem_of_tendsto h (.of_forall hu)
  have hl : Tendsto (fun n => tv (u n) y + (flowL d + 1 : ℝ)*tv (u n) y) atTop (𝓝 0) := by
    simpa using (tendsto_tv_self h).add ((tendsto_tv_self h).const_mul (flowL d + 1 : ℝ))
  refine chain_iff_circle.mpr fun ε hε => ?_
  obtain ⟨i,hi⟩ := (hl.eventually (gt_mem_nhds (half_pos hε))).exists
  obtain ⟨j,hj,hij⟩ := ((tendsto_tv_self h |>.eventually (gt_mem_nhds (half_pos hε))).and
    (hφ.eventually (eventually_gt_atTop (φ i)))).exists
  have hc : D.circle q (tv (u i) (u j)) (u i) := by
    apply orbit_walk hD q (hu i) (Nat.sub_pos_of_lt hij) (hu i)
    unfold u
    rw [← iterate_add_apply,Nat.sub_add_cancel hij.le]
  apply ((hc.move hD hy).mono)
  change tv (u i) y + _ < ε/2 at hi
  change tv (u j) y < ε/2 at hj
  rw [tv_symm y]
  linarith [tv_triangle (u i) y (u j),tv_symm y (u j)]

theorem finiteChain.nearest (h : D.finiteChain q) (hD : D.Stochastic) (hx : simplex x) :
    ∃ a : ℕ → V d, (∀ n, D.chain q (a n)) ∧
      Tendsto (fun n => tv ((D.fluid q)^[n] x) (a n)) atTop (𝓝 0) := by
  let u := fun n => (D.fluid q)^[n] x
  have hu (n : ℕ) : simplex (u n) := iter_simplex hD _ hx _
  obtain ⟨b,_,φ,hφ,ht⟩ := (simplex_compact d).tendsto_subseq (x := u) hu
  have hb := cluster_chain hD hx hφ.tendsto_atTop (q := q) ht
  choose a ha hm using fun n => finite_min h ⟨_,hb⟩ (tv (u n))
  refine ⟨a,ha,tendsto_order.mpr ⟨fun r hr => .of_forall fun n =>
    hr.trans_le (tv_nonneg ..),fun r hr => ?_⟩⟩
  by_contra hn
  choose m hm' hbad using frequently_atTop.mp (not_eventually.mp hn)
  obtain ⟨z,_,ψ,hψ,hz⟩ := (simplex_compact d).tendsto_subseq (x := u ∘ m) fun n => hu _
  have hs := cluster_chain hD hx ((tendsto_atTop_mono hm' tendsto_id).comp
    hψ.tendsto_atTop) (q := q) hz
  obtain ⟨n,hn'⟩ := ((tendsto_tv_self hz).eventually (gt_mem_nhds hr)).exists
  exact hbad (ψ n) (((hm _).2 (show _ ∈ _ from ⟨z,hs,rfl⟩)).trans_lt hn')

theorem finiteChain.phase (h : D.finiteChain q) (hD : D.Stochastic) :
    D.phaseConclusion q := by
  refine ⟨fun a => ⟨h.period hD,fun ⟨_,hp⟩ => hp.chain hD⟩,fun x hx => ?_⟩
  obtain ⟨a,ha,ht⟩ := h.nearest hD hx
  obtain ⟨δ,hδ,hs⟩ := finite_sep h
  let u := fun n => (D.fluid q)^[n] x
  have hl : Tendsto (fun n => tv (u (n+1)) (a (n+1)) + flowL d * tv (u n) (a n))
      atTop (𝓝 0) := by simpa only [mul_zero,add_zero,Function.comp_def] using (ht.comp (tendsto_add_atTop_nat 1)).add (ht.const_mul (flowL d : ℝ))
  obtain ⟨k,hk⟩ := eventually_atTop.mp (hl.eventually (gt_mem_nhds hδ))
  obtain ⟨y,hy,hy'⟩ := (ha k).back hD k
  obtain ⟨n,hp⟩ := h.period hD hy
  have he : ∀ m ≥ k, (D.fluid q)^[m] y = a m := by
    intro m hm
    induction m,hm using Nat.le_induction with
    | base => exact hy'
    | succ m hm ih =>
      rw [iterate_succ_apply',ih]
      by_contra hne
      have h1 := hs _ ((ha m).next hD) _ (ha (m+1)) hne
      have h2 := flow_lip hD q (u m) (a m)
      have h3 : u (m+1) = D.fluid q (u m) := iterate_succ_apply' ..
      rw [← h3,tv_symm] at h2
      have h4 : tv (u (m+1)) (a (m+1)) + flowL d * tv (u m) (a m) < δ := hk m hm
      linarith [tv_triangle (D.fluid q (a m)) (u (m+1)) (a (m+1))]
  exact ⟨y,n,hp,ht.congr' ((eventually_ge_atTop k).mono fun m hm =>
    congrArg (tv (u m)) (he m hm).symm)⟩

end Arm
end Competing
