module
public import Solutions.Empirical.Dominate
public import Solutions.Opening.Source

/-! Equality with the sampled row needs equality only of sampled C decisions. Opposite C lags vanish and responsive D changes cannot affect any relevant word bit. -/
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

open Calendar.Logic.Table.Frame
variable {s l r j : ℕ}
local notation "J" => rounds B.lam
local notation "L" => period n
local notation "H" => half n
local notation "S" => Calendar.span n

def noEffect (B : Board n) (path : ℕ → Row (2*n) (memory n) b.N) (K t : ℕ) :=
  ∀ (k : Step n) (i : Fin b.N) (j : Pos n),
    path (back t k) i = ctrl j → ref j = true → take K (path (back t k)) i = false → B.line j k = 0

def synced (P : Plan (2*n) (memory n)) (b : Budget)
    (x : Row (2*n) (memory n) b.N) (z : Film (2*n) (memory n) b.N)
    (d a : ℕ) (init : Bool) (u : ℕ) :=
  ∀ i, lane (actual P b x z u i) → take b.K (actual P b x z u) i =
    policy (Colony.residue n d) a init b.K u (probe P d a init b.K z u) i

theorem pair_only {k : Step n} (ht : S ≤ t) (hf : focused n Vₜ t)
    (hv : 0 < Vₜ (back t k)) (hr : R t) (hn : ¬R (back t k)) :
    Calendar.residue k = H := by
  have hh := back_bounds t k ht
  have he := hf _ (by omega) hh.2.1 hv
  have hp : Calendar.residue k ≡ 0 [MOD H] :=
    he.add_left_cancel (by rw [add_zero];exact (reached (k := k) ht).reduce.symm)
  rcases residue_pair (half_pos _) hp with h|h
  · have hv' := reached (k := k) ht
    rw [h] at hv'
    unfold reaches at hv'
    rw [add_zero] at hv'
    exact (hn (hv'.symm.trans hr)).elim
  simpa using h

namespace Run
variable (h : Run B ε θ κ η b T z)
include h

theorem bit_equal (ht : start n ≤ t) (hr : R t) (hf : focused n Vₜ t)
    (he : noEffect (b := b) B X b.K t)
    (hp : ∀ u, Parent n t u → synced A b x z d a init u)
    (k : Step n) (i : Fin b.N) (j : Pos n) (hi : X (back t k) i = ctrl j) :
    issue A (z (back t k) i) j (take b.K (X (back t k)) i) k =
    issue A (z (back t k) i) j (π₀ (back t k) (Y (back t k)) i) k := by
  have hh : S ≤ t := by unfold start at ht;rw [span_eq];omega
  have hl := back_bounds t k hh
  have hc : Common (X (back t k)) (Y (back t k)) :=
    common (by unfold start at ht;rw [span_eq] at hl;omega)
  have hy := (hc i j).mp hi
  by_cases hj : ref j = true
  · have hn : ¬lane (Y (back t k) i) := by rw [hy,lane_ctrl,hj];decide
    rw [policy,ite_eq_right (fun h' => hn h'.2),hy,normal,hj]
    cases ha : take b.K (X (back t k)) i
    · exact same A _ (he k i j hi hj ha) _ _
    rfl
  have hj' := Bool.eq_false_iff.mpr hj
  have ho : lane (X (back t k) i) := by rw [hi,lane_ctrl];exact hj'
  by_cases hs : k ∈ samples n
  · rw [show take b.K (X (back t k)) i = _ from hp _ (back_parent hh hs) i ho]
  by_cases hq : R (back t k)
  · have ha : R (back t k + (k.val+1)) := by
      change R (back t k + ticks k);rw [hl.2.2];exact hr
    exact same A _ ((control_lag B j hj' k (aligned hq ha)).trans (ite_eq_right hs)) _ _
  rw [policy,ite_eq_right (fun h' => hq h'.1),hy,normal,hj']
  rcases (level (P := A) (b := b) (x := x) (z := z) (back t k)).1.eq_or_lt with hv|hv
  · rw [zero h.fit.legal hv.symm i ho]
  apply same
  change B.line j k = 0
  rw [Board.line,ite_eq_right hj,Schedule.opposite _ (pair_only hh hf hv hr hq)]

theorem exact (ht : start n ≤ t) (hr : R t) (hf : focused n Vₜ t)
    (he : noEffect (b := b) B X b.K t)
    (hp : ∀ u, Parent n t u → synced A b x z d a init u) :
    (high (X t)).card = (high (Y t)).card := by
  have hl : memory n + 2 ≤ t := ht
  apply le_antisymm
  · apply ordered_count hl (fun _ _ _ _ => rfl) (fun _ => rfl)
    intro k u hu U V i j hi
    have hk : u = back t (n := n) k := by unfold back ticks;omega
    subst u
    have := k.isLt
    have hc : Common (X (back t k)) (Y (back t k)) :=
      common (by unfold back ticks;omega)
    exact fun hh => (h.bit_equal ht hr hf he hp k i j ((hc i j).mpr hi)).symm.trans hh
  apply ordered_count hl (fun _ _ _ _ => rfl) (fun _ => rfl)
  intro k u hu U V i j hi
  have hk : u = back t (n := n) k := by unfold back ticks;omega
  subst u
  exact fun hh => (h.bit_equal ht hr hf he hp k i j hi).trans hh

theorem propagate (ha : start n ≤ a) (hs : a ≤ s) (ht : s ≤ t) (hr : R t)
    (hf : ∀ u, s ≤ u → u ≤ t → R u → focused n Vₜ u ∧ noEffect (b := b) B X b.K u)
    (hp : ∀ u, s ≤ u+blockLen n → u < s → R u → synced A b x z d a init u) :
    (high (X t)).card = (high (Y t)).card := by
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    have hh := hf t ht le_rfl hr
    apply h.exact (by omega) hr hh.1 hh.2
    intro u hu
    have hd := hu.same.trans hr
    have hl := hu.lt
    rcases lt_or_ge u s with hm|hm
    · exact hp _ (ht.trans hu.near) hm hd
    have he := ih u hl hm hd (fun _ h₁ h₂ => hf _ h₁ (h₂.trans hl.le))
    have hc : Common (X u) (Y u) := common (by unfold start at ha;omega)
    intro i hi
    rw [policy,ite_eq_left (show R u ∧ _ from ⟨hd,(hc.lane_eq _).mp hi⟩),
      ite_eq_right (by omega : ¬u < a)]
    exact hc.same hi he

end Run

end Empirical
end Competing
