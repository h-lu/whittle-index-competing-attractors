module
public import Solutions.Relay.Course
public import Solutions.Window.Clear

/-! Extract a course from a prepared empirical frame. Ordinary post-origin noise propagates the initial residue restrictions by strict negative drift. -/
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

open Logic.Table
variable {κ : ℝ}

theorem quiet (h : Signal.activity y t = 0) : 0 ≤ y t := by
  by_contra! hn
  have hp : 0 < Signal.activity y t := lt_min zero_lt_one
    ((neg_pos.mpr hn).trans_le (le_max_left ..))
  exact hp.ne' h

namespace Origin
variable (f : U.Frame w δ β κ (Signal.activity y) y a b j) (ha : readyAt U.circuit.n j a ≤ s) (hb : s+T ≤ b)
  (hc : ∀ t, span U.circuit.n < t → t ≤ T → Ordinary (U.circuit.layout.board w δ) β (Signal.activity (atTime y s)) (atTime y s) t)
include f ha hb hc

theorem propagate {d : ℕ} (hd : d ∣ L)
    (hz : ∀ t, t ≤ S → t ≤ T → 0 < v (s+t) → t ≡ 0 [MOD d]) :
    ∀ t, t ≤ T → 0 < v (s+t) → t ≡ 0 [MOD d] := by
  intro t
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    intro ht hv
    by_cases h₀ : t ≤ S
    · exact hz _ h₀ ht hv
    have hm : margin nn (count nn) + a ≤ s := by
      unfold readyAt after at ha;omega
    have hn : S ≤ s+t := by omega
    by_contra he
    have hz' : mean nn v (s+t) ≤ 0 := by
      apply mean_le hn
      intro u hu
      obtain ⟨hl,hh,hp⟩ := hu
      by_contra! hw
      have hx : s ≤ u := by rw [twice] at h₀;omega
      obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hx
      exact he (((Nat.ModEq.rfl.add_left_cancel hp).of_dvd hd).symm.trans (ih i (by omega)
        (by omega) hw))
    have hh := hc t (by omega) ht
    change |(B).residual β (Signal.activity (atTime y s)) (atTime y s) t| ≤ D/40 at hh
    rw [residual_at (by omega)] at hh
    have hp := f.track.descent f.stable f.win.safe (by omega : a+margin nn (count nn) ≤ s+t)
      (by omega) hv hh (by linarith)
    change v (s+t) + D/10 ≤ _ at hp
    linarith [show 0 < D from f.win.valid.delta.1]

theorem course (hr : D ≤ w/20)
    (hz : ∀ t, t ≤ S → t ≤ T → 0 < v (s+t) → t ≡ 0 [MOD H]) :
    Course U w δ β (atTime y s) T := by
  have hm : margin nn (count nn) + a ≤ s := by unfold readyAt after at ha;omega
  unfold margin at hm
  refine ⟨⟨f.win.gains,f.win.safe,f.win.valid,f.win.width,?_⟩,hr,f.track.quota,
    f.tiny,f.height,hc,propagate f ha hb hc (by unfold period;exact dvd_mul_left ..) hz,?_,?_⟩
  · intro t ht hu
    rw [residual_at (by omega)]
    exact f.win.noise _ (by omega) (by omega)
  · intro t ht hu hy
    obtain ⟨k,i,hk,hv⟩ := f.track.high f.stable (by omega : a+settle nn (count nn) ≤ s+t)
      (by omega) hy
    rw [← back_at ht] at hv
    exact ⟨k,i,hk,hv⟩
  intro t u ht hu hh hk he hv
  exact f.track.nearby f.stable (by omega : a+settle nn (count nn) ≤ s+u)
    (by omega) ((f.track.threshold f.stable).trans (by norm_num : (1:ℝ)/1000000000000 ≤ 1/10)
      |>.trans hv) (by omega) (by omega) (by omega) (he.add_left s)

end Origin

end Relay
end Calendar
end Competing
