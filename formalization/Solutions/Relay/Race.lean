module
public import Solutions.Relay.Duel

/-! One rising residue. Compare actual period readings only on a prefix where the preceding latches remain small. -/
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

variable {m : ℕ} {d c : Bool} {e x : ℝ}
local notation "atG" => fun (j : ℕ) (d : Gate I) => Circuit.avg C ((A) j) d

structure Race (U : Logic.Table I) (w δ : ℚ) (β : ℝ) (y : ℕ → ℝ) (T a b : ℕ) (η : ℝ) : Prop where
  course : Course U w δ β y T
  single : Single U.circuit.n y T
  seed : Seed U.circuit.n y
  began : U.Rest (rows ((U.circuit.layout.board w δ).gates y) (6000*period U.circuit.n))
  first : First U w δ y a
  horizon : b * period U.circuit.n + half U.circuit.n ≤ T
  small : η ≤ 1/1000
  pos : 0 < η
  errors : ∀ k, 6000 ≤ k → k ≤ b → ∀ i,
    |disturbance U w δ β y (k*period U.circuit.n) i| ≤ η/2

def Low (U : Logic.Table I) (w δ : ℚ) (y : ℕ → ℝ) (m : ℕ) :=
  ∀ k, 6000 ≤ k → k < m → ∀ d,
    U.circuit.avg (rows ((U.circuit.layout.board w δ).gates y) (k*period U.circuit.n)) (latch d) ≤ 1/20

structure OpenRow (U : Logic.Table I) (p : Fin U.circuit.n → ℝ) : Prop where
  silent : Group U p mute 0
  clear : Group U p conflict 0
  alarm : Group U p Gate.alarm 0
  fire : Group U p Gate.fire 0

theorem Sleeping.openRow (h : Sleeping U p) : OpenRow U p :=
  ⟨h.mute,h.conflict,h.bell,h.fire⟩

namespace Race
variable (f : Race U w δ β y T a b η)
include f

theorem early : 6000 < a := f.first.early
theorem late : a ≤ startBy δ := f.first.late
theorem gains : U.Gains := f.course.win.gains
theorem err : η ≤ 3/5 := by linarith [f.small]

theorem preclip (hk : 6000 ≤ k) (hb : k+1 ≤ b) (hu : 3/10 ≤ (ℳ) k) (hv : 3/10 ≤ (ℳ) (k+1)) :
    step U ((A) k) 0 ((Zₗ) (k+1)) η := by
  have hw := prior_bound hb f.horizon
  have hw' := prior_bound (by omega : k ≤ b) f.horizon
  simpa only [mul_div_cancel₀ η (by norm_num : (2:ℝ) ≠ 0),mul_div_cancel₀] using
    f.course.accurate f.single (by omega : 4000 ≤ k) hw (f.course.hot (by omega) hu)
      (f.course.hot (by omega) hv) (f.errors _ hk (by omega)) (f.errors _ (by omega) hb)

theorem quiet (hl : Low U w δ y m) (hm : m ≤ b) (hk : 6000 ≤ k) (hu : k ≤ m) :
    OpenRow U ((A) k) ∧ 3/5 ≤ (ℳ) k ∧ (6001+wait δ ≤ k → (ℳ) k = 1) := by
  have hb := prior_bound (hu.trans hm) f.horizon
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    have hy (j) (hj : 6000 ≤ j) (hu' : j < k) :=
      ih j hu' hj (hu'.le.trans hu) (prior_bound hu'.le hb)
    have ha := f.course.rise f.seed hk (by omega) (fun i hi hi' => (hy i hi hi').1.fire.out)
    refine ⟨?_,ha⟩
    rcases hk.eq_or_lt with rfl|hk
    · exact (sleeping f.began).openRow
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    have hw := hy k (by omega) (by omega)
    have ht := f.preclip (by omega : 6000 ≤ k) (by omega)
      ((by norm_num : (3:ℝ)/10 ≤ 3/5).trans hw.2.1) ((by norm_num : (3:ℝ)/10 ≤ 3/5).trans ha.1)
    have hh (d) := (hl k (by omega) (by omega) d).trans (by norm_num : (1:ℝ)/20 ≤ 1/10)
    exact ⟨ht.openGate f.err (hh true),ht.single f.err (legal _) rfl,
      ht.disarmed f.err hw.1.alarm hw.1.clear (hh false),ht.quiet f.err hw.1.alarm⟩

end Race

structure Prefix (U : Logic.Table I) (w δ : ℚ) (β : ℝ) (y : ℕ → ℝ) (T a b : ℕ) (η : ℝ) (m : ℕ) : Prop
    extends Race U w δ β y T a b η where
  low : Low U w δ y m
  within : m ≤ b

namespace Prefix
variable (f : Prefix U w δ β y T a b η m)
include f

theorem unmuted (hk : 6000 ≤ k) (hu : k ≤ m) : OpenRow U ((A) k) :=
  (f.quiet f.low f.within hk hu).1

theorem heat (hk : 6000 ≤ k) (hu : k ≤ m) : 3/10 ≤ (ℳ) k :=
  (by norm_num : (3:ℝ)/10 ≤ 3/5).trans (f.quiet f.low f.within hk hu).2.1

theorem full (hk : 6001+wait δ ≤ k) (hu : k ≤ m) : (ℳ) k = 1 :=
  (f.quiet f.low f.within (by omega : 6000 ≤ k) hu).2.2 hk

theorem bright (hk : startBy δ ≤ k) (hu : k ≤ m) : Bright nn y (k*L) :=
  heated fun j hj hj' => f.full (by unfold startBy at hk;omega) (hj.trans hu)

theorem run (hk : 6000 ≤ k) (hu : k < m) : step U ((A) k) 0 ((Zₗ) (k+1)) η :=
  f.preclip hk (hu.trans_le f.within) (f.heat hk hu.le) (f.heat (by omega) hu)

theorem power_on (hk : a < k) (hu : k ≤ m) : Group U ((A) k) power 1 := by
  have hh := f.early
  induction k, hk using Nat.le_induction with
  | base =>
    exact (f.run (by omega) hu).powered f.err (legal _) f.first.hit
  | succ j hj ih =>
    exact (f.run (by omega) hu).powered f.err (legal _)
      (by rw [(ih (by omega)).avg];norm_num)

theorem input_bound (hk : 6000 ≤ k) (hu : k ≤ m) :
    |(atG) k input - (1/2-β/w)| ≤ η/2 := by
  have hb := prior_bound (hu.trans f.within) f.horizon
  exact f.course.average_input f.single (by omega) hb (f.course.hot (by omega) (f.heat hk hu))
    fun i _ => f.errors _ hk (hu.trans f.within) i

end Prefix

end Relay
end Calendar
end Competing
