module
public import Solutions.Accumulator.Locked
public import Solutions.Signal.Reference

/-! Physical positions during a full marker history. At an occupied slot every other passive gate is pinned at its appropriate endpoint. -/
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

theorem Single.aligned (hs : Single n y T) (hl : a*period n ≤ t) (hu : t < (b+1)*period n)
    (hb : t ≤ T) (hv : ∀ k, a ≤ k → k ≤ b → Signal.activity y (k*period n) = 1) :
    Signal.activity y t = Calendar.full n t := by
  rw [Calendar.full];split
  next he =>
    obtain ⟨j,rfl⟩ := origin he
    exact hv j (Nat.le_of_mul_le_mul_right hl (length_pos _))
      (Nat.le_of_lt_succ (lt_of_mul_lt_mul_right hu (by omega)))
  next he =>
    exact le_antisymm (le_of_not_gt fun h => he (hs t hb h)) (activity_unit ..).1

namespace Course
variable (h : Course U w δ β y T)
include h

theorem blank (ht : S ≤ t) (hb : t ≤ T)
    (hc : ∀ k : Step nn, ∀ j : Fin nn, residue k = slot j.succ → v (back t k) ≤ 14/100)
    (i) : (G) t i = 0 := by
  have hh : y t < 81/10 := by
    by_contra! hn
    obtain ⟨k,j,hk,hv⟩ := h.high _ ht hb hn
    exact hv.not_ge (hc k j hk)
  apply read_zero
  exact div_nonpos_of_nonpos_of_nonneg (by linarith [h.height i]) h.width.le

theorem place (hr : (C).layout.Room w δ) (ht : S < t) (hb : t ≤ T)
    (hv : ∀ k : Step nn, v (back t k) = Calendar.full nn (back t k))
    (he : t ≡ slot i.succ [MOD L]) :
    |y t - level i| ≤ ((C).layout.segment w:ℝ) := by
  have ha := h.absolute ht hb
  rw [Board.residual,Signal.base_eq _ _ hv,Board.base_direct _ _ ht.le he] at ha
  change |y t - (D - β +
    ((level i:ℝ)+(if (C).layout.ext i then 12*w else 0 : ℚ)) + (B).passive y t)| ≤ D/40 at ha
  rw [apply_ite Rat.cast] at ha
  push_cast at ha
  have hh : |(B).passive y t| ≤ (Calendar.star nn:ℝ)*w :=
    h.win.valid.messages_sum (fun k => y (back t k))
  have hw := abs_le.mp h.quota
  rw [abs_le]
  split_ifs at ha <;> constructor <;>
    linarith [(abs_le.mp ha).1,(abs_le.mp ha).2,(abs_le.mp hh).1,(abs_le.mp hh).2,
      hr.width',hr.lower,hr.rate',hr.real]

theorem mask_error (hr : (C).layout.Room w δ) (hs : Single nn y T)
    (ht : a*L+S ≤ t) (ht' : S < t) (hu : t < (b+1)*L) (hb : t ≤ T) (hp : 0 ≤ η)
    (hv : ∀ j, a ≤ j → j ≤ b → (ℳ) j = 1)
    (hx : ∀ j, a ≤ j → j ≤ b → ∀ i, |(A) j i - p i| ≤ η) (i) :
    |(G) t i - mask p t i| ≤ η := by
  by_cases hh : ∃ j : Fin nn, t ≡ slot j.succ [MOD L]
  · obtain ⟨j,hj⟩ := hh
    rw [mask_own hj]
    split
    next hi =>
      subst i
      have ht₀ := period_lt j.succ
      have he : t%L = slot j.succ := Eq.trans hj (Nat.mod_eq_of_lt ht₀)
      have hd : t = (t/L)*L+slot j.succ := by rw [← he,mul_comm,add_comm,Nat.mod_add_div]
      have hl := (Nat.le_div_iff_mul_le (length_pos nn)).2 (by omega : a*L ≤ t)
      have hr' := (Nat.div_lt_iff_lt_mul (length_pos nn)).2 hu
      have hx' := hx _ hl (by omega) j
      change |(G) (t/L*L+slot j.succ) j - p j| ≤ η at hx'
      rwa [← hd] at hx'
    next hi =>
      have hw : ∀ k : Step nn, v (back t k) = Calendar.full nn (back t k) := by
        intro k
        have := back_bounds t k ht'.le
        exact hs.aligned (by omega) (by omega) (by omega) hv
      rw [Board.gates,hr.other_gate (h.place hr ht' hb hw hj) hi,sub_self,abs_zero];exact hp
  have hz : mask p t i = 0 := of_not_not fun hn => hh (mask_source hn)
  have hf : (G) t i = 0 := by
    apply h.blank ht'.le hb
    intro k j hj
    by_contra! hn
    have := back_bounds t k ht'.le
    have hl := hs _ (by omega) (by linarith : 0 < v (back t k))
    have hr' := reached (k := k) ht'.le
    rw [hj] at hr'
    exact hh ⟨j,by simpa using (show t ≡ 0+slot j.succ [MOD L] from Nat.ModEq.trans hr' (hl.add_right _))⟩
  rw [hf,hz,sub_self,abs_zero];exact hp

end Course

end Relay
end Calendar
end Competing
