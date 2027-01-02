module
public import Solutions.Relay.Match

/-! Bounded-time ignition of both alarms when a marker rises opposite an existing primary. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Function
open scoped Classical
namespace Competing

open Memory Function
namespace Calendar
open Logic Logic.Gate
namespace Relay
variable {I : Type} [Fintype I] {U : Logic.Table I} {n s t k l r u a b j T : ℕ}
  {w δ : ℚ} {β η : ℝ} {y : ℕ → ℝ} {i : Fin U.circuit.n}
  {g : Gate I}

local notation "C" => U.circuit
local notation "nn" => U.circuit.n
local notation "B" => U.circuit.layout.board w δ
local notation "L" => period nn
local notation "H" => half nn
local notation "S" => span nn
local notation "D" => (δ:ℝ)
local notation "v" => Signal.activity y
local notation "G" => Board.gates B y
local notation "O" => rows G

local notation "F" => Fin U.circuit.n → ℝ
local notation "Z" => fun t i => Board.raw B i (y (t+slot i.succ))
variable {p q z : Fin U.circuit.n → ℝ}

local notation "A" => fun j : ℕ => rows G (j*L)
local notation "Zₗ" => fun j : ℕ => pre U w δ y (j*L)
local notation "ℳ" => fun j : ℕ => Signal.activity y (j*L)
local notation "Δ" => fun j : ℕ => disturbance U w δ β y (j*L)

local notation "M" => Circuit.avg C
local notation "X" => fun j : ℕ => rows G (j*L-H)
local notation "P" => fun j : ℕ => Circuit.avg C ((A) j) power

local notation "Y" => atTime y H
local notation "A₁" => fun j : ℕ => rows (Board.gates B Y) (j*L)
local notation "X₁" => fun j : ℕ => rows (Board.gates B Y) (j*L-H)
local notation "ℳ₁" => fun j : ℕ => Signal.activity Y (j*L)

namespace Course
section

variable (h : Course U w δ β y T) (ha : 4000 ≤ a) (hb : (a+5)*period U.circuit.n + half U.circuit.n ≤ T)
    (hv : 3/5 ≤ Signal.activity y (a*period U.circuit.n))
    (hp : 4/10 ≤ U.circuit.avg (rows ((U.circuit.layout.board w δ).gates y) (a*period U.circuit.n)) power)
include h ha hb hv
theorem active_step (hk : a ≤ k) (hu : k < a+5) :
    step U ((A) k) ((X) k) ((Zₗ) (k+1)) (3/5) := by
  have hh := prior_bound (by omega : k+1 ≤ a+5) hb
  exact h.trans (by omega) hh (h.warm hv (by omega) (by omega) (by omega))

include hp
theorem two :
    Group U ((A) (a+1)) power 1 ∧ Group U ((A) (a+2)) power 1 := by
  have hl : Group U ((A) (a+1)) power 1 :=
    (h.active_step ha hb hv le_rfl (by omega)).powered le_rfl (legal _) hp
  exact ⟨hl,(h.active_step ha hb hv (by omega : a ≤ a+1) (by omega)).powered le_rfl
    (legal _) (by rw [hl.avg];norm_num)⟩

theorem ignite (hx : Group U ((X) (a+2)) power 1) :
    Group U ((A) (a+5)) alarm 1 ∧ Group U ((A) (a+5)) fire 1 := by
  have hc : Group U ((A) (a+3)) conflict 1 :=
    (h.active_step ha hb hv (by omega : a ≤ a+2) (by omega)).conflict le_rfl
      (h.two ha hb hv hp).2 hx
  have hr : Group U ((A) (a+4)) alarm 1 :=
    (h.active_step ha hb hv (by omega : a ≤ a+3) (by omega)).ring le_rfl (legal _)
      (Or.inr (Or.inr hc))
  exact h.sound (by omega) hb hr (h.warm (k := a+5) hv (by omega) (by omega) (by omega))
end

variable (h : Course U w δ β y T)
include h

theorem duel {z : ℕ → ℝ} (hr : Empirical.Rival U w δ (Signal.activity z) z s)
    (he : y = atTime z s) (hb : b*L+L ≤ T) (hk : startBy δ+2*wait δ+7 ≤ k)
    (hu : k ≤ b) : (ℳ) k = 0 ∧ (ℳ₁) k = 0 := by
  obtain ⟨hs,hc⟩ := started hr.toLaunch
  rw [← he] at hs hc
  have ht : b*L+H ≤ T-H := by unfold period at *;omega
  have ht' : b*L+H ≤ T := by omega
  have h' := h.shift (a := H) (b := T-H) (by simp [Nat.ModEq]) (by unfold period at *;omega)
  obtain ⟨a,hf⟩ := h.first hs hc (prior_bound (by omega) ht')
  obtain ⟨hs',hc'⟩ := elder hr he
  have ha : 4000 ≤ a := by have := hf.early;omega
  have hl := hf.late
  have hv := hf.high a (by have := hf.early;omega) le_rfl
  obtain ⟨hh,hv'⟩ := h'.before hs' hc' hf (by have := hf.early;omega) le_rfl
    (prior_bound (by omega) ht)
  have hp : 4/10 ≤ (M) ((A₁) a) power := by rw [(guard_power hh).avg]; norm_num
  have hl₁ := prior_bound (by omega : a+5 ≤ b) ht'
  have hl₂ := prior_bound (by omega : a+5 ≤ b) ht
  have hy : Group U ((X) (a+2)) power 1 := by
    rw [cross_back (a+1)]
    exact (h'.two ha hl₂ hv' hp).1
  have hy' : Group U ((X₁) (a+2)) power 1 := by
    rw [cross_ahead (by omega : 0 < a+2)]
    exact (h.two ha hl₁ hv hf.hit).2
  obtain ⟨ha₁,ha₂⟩ := h.ignite ha hl₁ hv hf.hit hy
  obtain ⟨ha₃,ha₄⟩ := h'.ignite ha hl₂ hv' hp hy'
  exact ⟨h.clear (by omega) ht' ha₁ ha₂ (by omega) hu,
    h'.clear (by omega) ht ha₃ ha₄ (by omega) hu⟩

omit h in
theorem paired {n : ℕ} (ht : t ≡ 0 [MOD half n]) :
    ∃ k, t = k*period n ∨ t = half n+k*period n := by
  obtain ⟨j,hj⟩ := Nat.modEq_zero_iff_dvd.mp ht
  refine ⟨j/2,?_⟩
  rcases (show j = 2*(j/2) ∨ j = 2*(j/2)+1 by omega) with he|he
  · rw [he] at hj; exact Or.inl (hj.trans (by unfold period;ring))
  rw [he] at hj; exact Or.inr (hj.trans (by unfold period;ring))

def clearing (δ : ℚ) := startBy δ+2*wait δ+7

theorem cleared {z : ℕ → ℝ} (hr : Empirical.Rival U w δ (Signal.activity z) z s)
    (he : y = atTime z s) (ht : clearing δ * L ≤ t) (hu : t+L ≤ T) : v t = 0 := by
  by_contra hn
  have hv := lt_of_le_of_ne (activity_unit y t).1 (Ne.symm hn)
  obtain ⟨k,hk⟩ := paired (h.support t (by omega) hv)
  have hl : clearing δ ≤ k := by
    apply Nat.lt_succ_iff.mp
    apply lt_of_mul_lt_mul_right _ (Nat.zero_le L)
    rw [Nat.succ_mul]
    have : H < L := by unfold period; have := half_pos nn;omega
    omega
  have hd := h.duel (b := k) hr he (by omega) hl le_rfl
  apply hn
  rcases hk with rfl|rfl
  · exact hd.1
  exact hd.2

end Course

end Relay
end Calendar
end Competing
