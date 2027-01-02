module
public import Solutions.Relay.Warm
public import Solutions.Relay.Delay

/-! Initial histories and ascent up to the first power threshold. -/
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

def Seed (n : ℕ) (y : ℕ → ℝ) := hist (fun j => Signal.activity y (j*period n)) 6001 (3/5 ≤ ·)

def startBy (δ : ℚ) := 8002 + wait δ

theorem started {Y : ℕ → ℝ} (h : Empirical.Launch U w δ (Signal.activity Y) Y t) :
    Seed nn (atTime Y t) ∧ U.Rest (rows ((B).gates (atTime Y t)) (6000*L)) := by
  have hh (j : ℕ) (hj : j ≤ 6000) : t+j*L ≤ t+40*S := by
    rw [span,← mul_assoc]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _
  constructor
  · intro j hj _
    have he : t+j*L ≡ t [MOD L] := by simp
    exact (by norm_num : (3:ℝ)/5 ≤ 63/100).trans (h.level (t+j*L) (by omega) (hh _ (by omega)) he).1
  have he : t+6000*L ≡ t [MOD L] := by simp
  have hc := (h.cold _ (by omega) (hh 6000 le_rfl) he).rest
  intro i hi
  simpa only [rows,Board.gates,atTime,add_assoc] using hc i hi

structure First (U : Logic.Table I) (w δ : ℚ) (y : ℕ → ℝ) (a : ℕ) : Prop where
  early : 6000 < a
  late : a ≤ startBy δ
  small : ∀ j, 6000 ≤ j → j < a →
    U.circuit.avg (rows ((U.circuit.layout.board w δ).gates y) (j*period U.circuit.n)) power < 4/10
  hit : 4/10 ≤ U.circuit.avg (rows ((U.circuit.layout.board w δ).gates y) (a*period U.circuit.n)) power
  rest : ∀ j, 6000 ≤ j → j ≤ a →
    Sleeping U (rows ((U.circuit.layout.board w δ).gates y) (j*period U.circuit.n))
  high : ∀ j, 6000 ≤ j → j ≤ a → 3/5 ≤ Signal.activity y (j*period U.circuit.n)

namespace Course
variable (h : Course U w δ β y T) (hs : Seed U.circuit.n y)
include h hs

theorem rise (hk : 6000 ≤ k) (hb : k*L ≤ T)
    (hq : ∀ j, 6000 ≤ j → j < k → (A) j (C).output = 0) :
    3/5 ≤ (ℳ) k ∧ (6001+wait δ ≤ k → (ℳ) k = 1) := by
  rcases hk.eq_or_lt with rfl|hk
  · exact ⟨hs 6000 (by omega) (by omega),by omega⟩
  exact h.climb (a := 6001) (by omega) hb hs (fun _ hj hu => hq _ (by omega) (by omega)) hk le_rfl

variable (hr : U.Rest (rows ((U.circuit.layout.board w δ).gates y) (6000*period U.circuit.n)))
include hr

theorem below (hk : 6000 ≤ k) (hb : k*L+H ≤ T)
    (hp : ∀ j, 6000 ≤ j → j < k → (P) j < 4/10) :
    Sleeping U ((A) k) ∧ 3/5 ≤ (ℳ) k ∧ (6001+wait δ ≤ k → (ℳ) k = 1) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    have hy (j) (hj : 6000 ≤ j) (hu : j < k) :=
      ih j hu hj (prior_bound hu.le hb) (fun i hi hi' => hp i hi (by omega))
    have ha := h.rise hs hk (by omega) (fun i hi hi' => (hy i hi hi').1.fire.out)
    refine ⟨?_,ha⟩
    rcases hk.eq_or_lt with rfl|hk
    · exact sleeping hr
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    have hw := hy k (by omega) (by omega)
    have ht := h.sharp (by omega : 4000 ≤ k) hb ((by norm_num : (3:ℝ)/10 ≤ 3/5).trans hw.2.1)
      ((by norm_num : (3:ℝ)/10 ≤ 3/5).trans ha.1)
    exact ht.sleep h.win.gains (by norm_num) (legal k) (Logic.Table.rowLegal w δ y _) (by norm_num)
      hw.1 (hp k (by omega) (by omega)).le

theorem first (hb : startBy δ * L+H ≤ T) : ∃ a, First U w δ y a := by
  have hc : ∃ j, 6000 ≤ j ∧ j ≤ startBy δ ∧ 4/10 ≤ (P) j := by
    by_contra! hn
    let j := 8001+wait δ
    have he : startBy δ = j+1 := by unfold j startBy;omega
    have ht (l : ℕ) (hl : 6000 ≤ l) (hu : l ≤ startBy δ) :=
      h.below hs hr hl (prior_bound hu hb) (fun i hi hi' => hn i hi (by omega))
    have hj : j ≤ startBy δ := by omega
    have hv : Bright nn y (j*L) := by
      apply heated
      intro l hl hh
      have hx : 6001+wait δ ≤ l := by unfold j at hh;omega
      exact (ht l (by omega) (by omega)).2.2 hx
    have ho : Group U ((A) j) outside 1 :=
      fun _ hi => h.outside_one (length_of (by unfold j;omega : 4000 ≤ j)) (prior_bound hj hb)
        (mod_pair _ _) hv hi
    have hw := (ht _ (by omega : 6000 ≤ j+1) (by omega)).2.1
    have hh := h.trans (by unfold j;omega : 4000 ≤ j) (prior_bound (by omega) hb)
      ((by norm_num : (3:ℝ)/10 ≤ 3/5).trans hw)
    exact (hn (j+1) (by omega) (by omega)).not_ge (hh.light le_rfl (legal _) ho)
  let a := Nat.find hc
  obtain ⟨hl,hu,hp⟩ := Nat.find_spec hc
  have he : 6000 < a := by
    apply lt_of_le_of_ne hl
    intro hh
    have ha : (P) 6000 = 0 := (rest_group hr (by simp : power ≠ (input : Gate I))).avg
    rw [← hh,ha] at hp;norm_num at hp
  have hm (j) (hj : 6000 ≤ j) (hu' : j < a) : (P) j < 4/10 :=
    lt_of_not_ge fun hh => Nat.find_min hc hu' ⟨hj,by unfold a at *;omega,hh⟩
  have hv (j) (hj : 6000 ≤ j) (hu' : j ≤ a) :=
    h.below hs hr hj (prior_bound (hu'.trans hu) hb) (fun i hi hi' => hm i hi (hi'.trans_le hu'))
  exact ⟨a,he,hu,hm,hp,fun j hj hu' => (hv j hj hu').1,fun j hj hu' => (hv j hj hu').2.1⟩

end Course

end Relay
end Calendar
end Competing
