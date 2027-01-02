module
public import Solutions.Relay.Route
public import Solutions.Signal.Direct

/-! Eliminate the opposite heat and traffic on a single-marker run. A recent full memory supplies a completely saturated outside gate. -/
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

def Hot (n : ℕ) (y : ℕ → ℝ) (s : ℕ) :=
  ∀ u, s ≤ u+span n → u < s+half n → u ≡ s [MOD period n] → 1/5 ≤ Signal.activity y u

def Bright (n : ℕ) (y : ℕ → ℝ) (s : ℕ) :=
  ∀ u, s ≤ u+span n → u < s+half n → u ≡ s [MOD period n] → Signal.activity y u = 1

theorem prior {n} (hr : u ≡ s [MOD period n]) (hh : u < s+half n) : u ≤ s := by
  by_contra! hu
  have hd := (Nat.modEq_iff_dvd' hu.le).mp hr.symm
  have hl := Nat.le_of_dvd (by omega : 0 < u-s) hd
  unfold period at hl;omega

theorem Hot.heat_one (h : Hot n y t) (ht : span n ≤ t) (i : Fin n) :
    heat i (Signal.activity y) (t+slot i.succ) = 1 := by
  apply heat_full
  intro k hk
  have hh := back_bounds (t+slot i.succ) k (by omega)
  exact h _ (by omega) (by have := slot_lt i.succ;omega) (from_slot ht hk)

theorem Bright.high (h : Bright n y t) (ht : span n ≤ t) (i : Fin n) :
    external i (Signal.activity y) (t+slot i.succ) = 1 := by
  apply avg_eq (slot_pos _) (period_lt _)
  intro k hk
  have hh := back_bounds (t+slot i.succ) k (by omega)
  rw [comp_apply,h _ (by omega) (by have := slot_lt i.succ;omega) (from_slot ht hk)]
  exact read_one (by norm_num)

theorem Single.faint_zero (hs : Single n y T) (ht : span n ≤ t) (hb : t+half n ≤ T)
    (hm : t ≡ 0 [MOD period n]) (i : Fin n) :
    faint i (Signal.activity y) (t+slot i.succ) = 0 := by
  have hl := slot_lt i.succ
  apply avg_eq (by have := half_pos n;omega) (by unfold period;omega)
  intro k hk
  have hh := back_bounds (t+slot i.succ) k (by omega)
  have hz : Signal.activity y (back (t+slot i.succ) k) ≤ 0 := by
    by_contra! hv
    have hu := hs _ (by omega) hv
    have he : (t+slot i.succ)%period n = slot i.succ := by
      simpa [Nat.ModEq,Nat.mod_eq_of_lt (period_lt i.succ)] using hm.add_right (slot i.succ)
    have hx := (Signal.aligned (by omega) he k).mp (by simpa [Nat.ModEq] using hu)
    have := half_pos n;omega
  exact read_zero hz

namespace Course
variable (h : Course U w δ β y T)
include h

theorem hot (ht : t ≤ T) (hv : 3/10 ≤ v t) : Hot nn y t := by
  intro u hl hu he
  have hh := prior he hu
  have hx := h.near u t (by omega) ht (by omega) (by omega) he (by linarith)
  linarith [(abs_le.mp hx).1]

theorem cold (hs : Single nn y T) (ht : S ≤ t) (hb : t+H ≤ T) (hm : t ≡ H [MOD L]) :
    O t = 0 := by
  funext i
  have hl := slot_lt i.succ
  have he : y (t+slot i.succ) < 81/10 := by
    by_contra! hv
    obtain ⟨k,j,hk,hh⟩ := h.high (t+slot i.succ) (by omega) (by omega) hv
    have hu := back_bounds (t+slot i.succ) k (by omega)
    have ha := hs (back (t+slot i.succ) k) (by omega) (by linarith)
    have hr := reached (k := k) (by omega : S ≤ t+slot i.succ)
    rw [hk] at hr
    have hx := (hm.add_right (slot i.succ)).symm.trans
      (Nat.ModEq.trans hr (ha.add_right (slot j.succ)))
    have hn := hx.eq_of_lt_of_lt (by unfold period;omega) (by rw [zero_add];exact period_lt _)
    have := slot_lt j.succ;omega
  exact read_zero (div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr (he.le.trans (Board.bottom_bound h.win.valid h.win.safe i))) h.width.le)

end Course

end Relay
end Calendar
end Competing
