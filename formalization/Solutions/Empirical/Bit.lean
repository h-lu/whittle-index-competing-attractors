module
public import Solutions.Empirical.Gates

/-! The bit order at a positive activation. Non-sampled C lags and passive responsive gates can only increase the prefix. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Function
open scoped Classical
namespace Competing

open Memory Memory.Node Colony
open Background
namespace Empirical
variable {m p N K t u : ℕ} {P : Plan m p}

variable {b : Budget} {η : ℝ}

open Calendar
variable {n a d T : ℕ} {κ : ℝ} {B : Board n} {ε : ℚ} {θ : Trim n}
  {x : Row (2*n) (memory n) b.N}
  {z : Film (2*n) (memory n) b.N}
local notation "A" => B.table.make ε θ
local notation "D" => (B.δ:ℝ)
local notation "β₀" => Hardware.β (B.apparatus ε θ) b.alpha
local notation "X" => actual A b x z
local notation "Vₜ" => v A b x z
local notation "Yₜ" => y A b x z

open Island
variable {init : Bool}
local notation "R" => Colony.residue n d
local notation "Y" => probe A d a init b.K z
local notation "π₀" => policy (m := 2*n) (p := memory n) (N := b.N) R a init b.K

theorem issued {j : Ctrl m} {k : Age p} {act : Bool} (e : Draw m p)
    (h : 0 < P.ρ) (hv : act ≠ ref j → 0 ≤ P.line j k) :
    issue P e j (ref j) k = true → issue P e j act k = true := by
  by_cases ha : act = ref j
  · rw [ha];exact id
  have he : act = !ref j := by cases act <;> cases hj : ref j <;> simp_all
  rw [he];exact increasing P e h (hv ha)

namespace Run
variable (h : Run B ε θ κ η b T z)
include h

theorem issue_high (ht : start n + margin n (Calendar.count n) ≤ t) (hu : t ≤ T)
    (hr : R t) (hv : 0 < Vₜ t)
    (k : Step n) (i : Fin b.N) (j : Pos n) (hi : X (back t k) i = ctrl j)
    (hy : Y (back t k) i = ctrl j)
    (hs : k ∈ samples n → ref j = false → take b.K (X (back t k)) i = true →
      π₀ (back t k) (Y (back t k)) i = true) :
    issue A (z (back t k) i) j (π₀ (back t k) (Y (back t k)) i) k = true →
      issue A (z (back t k) i) j (take b.K (X (back t k)) i) k = true := by
  have hp := h.fit.legal.survive
  have hh : Calendar.span n ≤ t := by unfold margin at ht;omega
  have hk : R (back t k + (k.val+1)) := by
    change R (back t k + ticks k);rw [(back_bounds t k hh).2.2];exact hr
  by_cases hj : ref j = true
  · have hn : ¬lane (Y (back t k) i) := by rw [hy,lane_ctrl,hj];decide
    rw [policy,ite_eq_right (fun h' => hn h'.2),hy,normal]
    apply issued _ hp
    intro ha
    exact h.sign ht hu hv k hi hj (Bool.eq_false_iff.mpr (by rwa [hj] at ha))
  have hj' := Bool.eq_false_iff.mpr hj
  by_cases hq : R (back t k)
  · have hl : (A).line j k = if k ∈ samples n then -B.α else 0 :=
      control_lag B j hj' k (aligned hq hk)
    by_cases hm : k ∈ samples n
    · rw [ite_eq_left hm] at hl
      have hn : (A).line j k ≤ 0 := hl.trans_le (neg_nonpos.mpr h.fit.built.valid.small.alpha.1.le)
      by_cases ha : take b.K (X (back t k)) i = true
      · rw [hs hm hj' ha,ha];exact id
      rw [Bool.eq_false_iff.mpr ha,← hj']
      cases π₀ (back t k) (Y (back t k)) i
      · rw [hj'];exact id
      have hh' := decreasing A (z (back t k) i) hp hn
      simpa [hj'] using hh'
    rw [same A _ (hl.trans (ite_eq_right hm))];exact id
  rw [policy,ite_eq_right (fun h' => hq h'.1),hy,normal]
  apply issued _ hp
  intro _
  have hm : k ∉ samples n := fun he => hq ((back_parent hh he).same.trans hr)
  change 0 ≤ B.line j k
  rw [Board.line,ite_eq_right hj]
  exact h.fit.built.valid.small.other _ hm

end Run

end Empirical
end Competing
