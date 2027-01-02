module
public import Solutions.Escape.Impact

/-! One feasible displacement followed indefinitely by exact
Whittle steps. For a terminal point we may keep the entire scalar
path in any prescribed uniform neighborhood. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Filter Topology Function
namespace Competing.Memory
open Node
variable {m p : ℕ} {A : Hardware m p} {v : QVec (size m p)} {q e : ℝ}
  {x : V (size m p)}

namespace Hardware

def displace (A : Hardware m p) (v : QVec (size m p)) (q : ℝ) (x : V (size m p))
    (k : ℕ) (e : ℝ) (t : ℕ) :=
  let f := (A.arm v).real.fluid q
  if t < k then f^[t] x else f^[t-k] (A.bump (f^[k] x) e)

theorem displaced (v q) (k e s) :
    A.displace v q x k e (s+1) = A.bump ((A.arm v).real.fluid q
      (A.displace v q x k e s)) (if s+1 = k then e else 0) := by
  unfold displace
  dsimp only
  rcases lt_trichotomy (s+1) k with h|h|h
  · rw [ite_eq_left h,ite_eq_left (by omega),ite_eq_right h.ne,bump_zero,iterate_succ_apply']
  · subst k
    simp [iterate_succ_apply']
  rw [ite_eq_right h.asymm,ite_eq_right (by omega),ite_eq_right h.ne',bump_zero,
    show s+1-k = s-k+1 by omega,iterate_succ_apply']

namespace Legal
variable (h : A.Legal)
include h

theorem change {y : V (size m p)} (hx : Competing.simplex x) (hy : Competing.simplex y)
    (q) : |A.y q x - A.y q y| ≤ tv x y/A.ε := by
  rw [Hardware.y,Hardware.y,← sub_div,sub_sub_sub_cancel_right,abs_div,
    abs_of_pos h.eps_real,scan_eq,scan_eq]
  refine div_le_div_of_nonneg_right (abs_sub_le_iff.mpr ⟨hx.through_tv hy _,
    (hy.through_tv hx _).trans_eq (tv_symm ..)⟩) h.eps_real.le

theorem close (hx : Competing.simplex x) {k : ℕ} (hk : 0 < k)
    (hs : (A.arm v).real.StableAt q (((A.arm v).real.fluid q)^[k] x))
    {r : ℝ} (hr : 0 < r) :
    ∃ e ∈ Set.Ioo (0:ℝ) r, (∀ t, Competing.simplex (A.displace v q x k e t)) ∧
      ∀ t, |A.y q (A.displace v q x k e t) - A.y q (((A.arm v).real.fluid q)^[t] x)| < r := by
  let f := (A.arm v).real.fluid q
  let u := f^[k] x
  have hv := Arm.iter_simplex (h.stochastic v) q hx
  have he := h.eps_real
  have hu : Competing.simplex u := hv k
  have hp : 0 < u (num (pool false)) := by
    unfold u
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    rw [iterate_succ_apply']
    exact h.interior v q (hv _) _
  obtain ⟨b,hb,hh⟩ := hs _ (mul_pos hr he)
  have ht : Tendsto (fun t => tv (A.bump u t) u) (𝓝[>] 0) (𝓝 0) := by
    have ha : Continuous (fun t => tv (A.bump u t) u) := by
      exact tv_continuous.comp' ((A.bump_cont u).prodMk continuous_const)
    simpa [bump_zero] using ha.continuousWithinAt (x := 0) (s := Set.Ioi 0) |>.tendsto
  have hh' := ht.eventually (gt_mem_nhds hb)
  have hw : ∀ᶠ e : ℝ in 𝓝[>] 0, 0 < e := self_mem_nhdsWithin
  have hw' : ∀ᶠ e : ℝ in 𝓝[>] 0, e < min r (u (num (pool false)) / (A.ε:ℝ)) :=
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (lt_min hr (div_pos hp he)))
  obtain ⟨e,he',he₀,he₁⟩ := (hh'.and (hw.and hw')).exists
  have he₂ : 0 < e := he₀
  obtain ⟨he₃,he₄⟩ := lt_min_iff.mp he₁
  have hgood := bump_simple (A := A) hu (mul_pos he he₂).le
    ((lt_div_iff₀' he).mp he₄).le
  have h' (t) : Competing.simplex (A.displace v q x k e t) := by
    unfold displace;dsimp only;split
    · exact hv t
    exact Arm.iter_simplex (h.stochastic v) q hgood _
  refine ⟨e,⟨he₂,he₃⟩,h',fun t => ?_⟩
  refine (h.change (h' t) (hv t) q).trans_lt ((div_lt_iff₀ he).mpr ?_)
  unfold displace
  dsimp only
  split
  · rw [tv_self];exact mul_pos hr he
  next ht =>
    have hg := hh _ hgood he' (t-k)
    rw [← iterate_add_apply,Nat.sub_add_cancel (le_of_not_gt ht)] at hg
    exact hg

end Legal
end Hardware
end Competing.Memory
