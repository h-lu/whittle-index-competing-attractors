module
public import Solutions.Empirical.Bit

/-! Couple every real activation on the residue to the isolated experiment running continuously from the prescribed string. -/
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

def initialized (P : Plan (2*n) (memory n)) (b : Budget)
    (x : Row (2*n) (memory n) b.N) (z : Film (2*n) (memory n) b.N)
    (a d : ℕ) (init : Bool) :=
  init = false → ∀ u, a ≤ u+blockLen n → u < a → Colony.residue n d u → v P b x z u = 0

theorem common (ht : 0 < t) : Common (X t) (Y t) := Background.common ht (fun _ => rfl)

namespace Run
variable (h : Run B ε θ κ η b T z)
include h

theorem dominate (ha : start n + margin n (Calendar.count n) ≤ a)
    (hz : initialized A b x z a d init) (ht : a ≤ t) (hu : t ≤ T) (hr : R t) :
    (0 < Vₜ t → (high (Y t)).card ≤ (high (X t)).card) ∧
    ∀ i, lane (X t i) → take b.K (X t) i = true → take b.K (Y t) i = true := by
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    have hp : memory n + 2 ≤ t := by unfold start at ha;omega
    have hh : Calendar.span n ≤ t := by rw [span_eq];omega
    have hd : 0 < Vₜ t → (high (Y t)).card ≤ (high (X t)).card := by
      intro hv
      apply ordered_count hp (fun _ _ _ _ => rfl) (fun _ => rfl)
      intro k u he U W i j hi
      have hs : u = back t (n := n) k := by unfold back ticks;omega
      subst u
      have hm := back_bounds t (n := n) k hh
      have hc : Common (X (back t k)) (Y (back t k)) := common (by rw [span_eq] at hm;omega)
      refine h.issue_high (ha.trans ht) hu hr hv k i j hi ((hc i j).mp hi) ?_
      intro hk hj hact
      change X (back t k) i = ctrl j at hi
      have hy : lane (X (back t k) i) := by rw [hi,lane_ctrl];exact hj
      have hl := back_parent hh hk
      have he := hl.same.trans hr
      have hhy := (hc.lane_eq _).mp hy
      rw [policy,ite_eq_left (show Colony.residue n d (back t k) ∧ _ from ⟨he,hhy⟩)]
      split
      next ha' =>
        by_contra! hn
        have hn' := hz (Bool.eq_false_iff.mpr hn) _ (ht.trans hl.near) ha' he
        exact Bool.false_ne_true ((zero h.fit.legal hn' i hy).symm.trans hact)
      exact (ih _ hl.lt (by omega) (by omega) he).2 i hy hact
    refine ⟨hd,fun i hi hv => ?_⟩
    have hc : Common (X t) (Y t) := common (by omega)
    rcases (level (P := A) (b := b) (x := x) (z := z) t).1.eq_or_lt with he|he
    · exact (Bool.false_ne_true ((zero h.fit.legal he.symm i hi).symm.trans hv)).elim
    exact hc.less hi (hd he) hv

theorem cap_close (ht : start n ≤ t) (hu : t ≤ T) :
    |cap A (X t)-1| ≤ 2*η := (h.precise ht hu).close h.fit.legal h.fit.size

theorem hit (ha : start n + margin n (Calendar.count n) ≤ a)
    (hz : initialized A b x z a d init) (ht : a ≤ t) (hu : t ≤ T) (hr : R t)
    (hx : rise (X t) b.K) : rise (Y t) b.K := by
  have hc : Common (X t) (Y t) := common (by unfold start at ha;omega)
  have hl := h.cap_close (x := x) (by omega : start n ≤ t) hu
  have hh : 0 < -Yₜ t :=
    lt_of_lt_of_le (by linarith [(abs_le.mp hl).1,h.fit.small,h.fit.built.valid.delta.2])
      ((rise_iff h.fit.mass).mp hx)
  have hv : 0 < Vₜ t := lt_min zero_lt_one (hh.trans_le (le_max_left ..))
  have hm := (h.dominate ha hz ht hu hr).1 hv
  unfold rise at hx ⊢
  rw [← hc.labels];omega

end Run

end Empirical
end Competing
