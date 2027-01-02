module
public import Solutions.Relay.Amplify

/-! Stopping at the first large latch. The losing copies remain below threshold for the next two updates, including a possible mute signal. -/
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

local notation "readings" => Calendar.read ∘ z
local notation "R" => (U.R:ℝ)
local notation "J" => (U.S:ℝ)

variable {o : ℕ}
local notation "Dₖ" => fun k => difference U ((A) k)
local notation "Eₖ" => fun k => balance U ((A) k)
local notation "V" => fun k d => request U ((A) k) d

theorem Prefix.extend (h : Prefix U w δ β y T a b η m) (hm : 6000 ≤ m)
    (hk : 6000 ≤ k) (hu : k < m+6) (hb : k < b) : step U ((A) k) 0 ((Zₗ) (k+1)) η := by
  rcases lt_or_ge k m with ht|ht
  · exact h.run hk ht
  have ha := (h.quiet h.low h.within hm le_rfl).2.1
  have hw := prior_bound (show k+1 ≤ b from hb) h.horizon
  have hv := prior_bound hb.le h.horizon
  exact h.preclip hk hb (h.course.warm ha ht (by omega) (by omega))
    (h.course.warm ha (by omega) (by omega) (by omega))

theorem ratio_short {g : ℝ} (hg : 512 ≤ g) (he : 0 ≤ e)
    (ht : floorVal g e k ≤ 1/20) (hl : l ≤ k+3) : ceilingVal g e l ≤ 1/20 := by
  apply le_trans _ (ratio hg he ht)
  exact sub_le_sub_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by linarith : 1 ≤ g) hl) he) e

structure Decision (U : Logic.Table I) (w δ : ℚ) (β : ℝ) (y : ℕ → ℝ)
    (T a b : ℕ) (η : ℝ) (m : ℕ) (d : Bool) : Prop extends Prefix U w δ β y T a b η m where
  lateChoice : a+22 ≤ m
  room : m+6 ≤ b
  large : 1/20 < U.circuit.avg (rows ((U.circuit.layout.board w δ).gates y) (m*period U.circuit.n)) (latch d)
  faint : ∀ k, m ≤ k → k ≤ m+2 →
    Below U (rows ((U.circuit.layout.board w δ).gates y) (k*period U.circuit.n)) (latch (!d)) (1/20)

namespace Contest
variable (h : Contest U w δ β y T a b η m n j l d x e)
include h

theorem lose_late (hlate : l+4 ≤ m) (hl : l ≤ k) (hu : k+3 ≤ m+2) (hb : m+6 ≤ b) :
    Below U ((A) (k+3)) (latch (!d)) (ceilingVal J e (k-l)) := by
  have ht := h.time
  have ho := h.order.trans h.after.le
  have he := h.early
  induction k with
  | zero => omega
  | succ k ih =>
    rcases le_or_gt (k+1+3) m with hm|hm
    · exact h.lose (by omega) hm
    rw [Nat.succ_sub (by omega : l ≤ k)]
    have hf := h.ceiling (by omega : a < k) (by omega)
      (h.extend (by omega) (by omega) (by omega) (by omega))
      (h.extend (by omega) (by omega) (by omega) (by omega)) (!d)
    exact hf.grow h.gains (legal _) (ih (by omega) (by omega)) (h.low_request (by omega) (by omega) _) h.positive.le

theorem decision (hm : 6000 ≤ m) (hb : m+6 ≤ b)
    (hv : ∃ c, 1/20 < (M) ((A) m) (latch c)) : Decision U w δ β y T a b η m d := by
  obtain ⟨c,hc⟩ := hv
  have ht := h.time
  have ho := h.order.trans_lt h.after
  have hh : l+4 ≤ m := by
    by_contra! hh
    exact hc.not_ge (h.slow hm (by omega) le_rfl c)
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 4 ≤ m)
  have he := h.early
  have hl := (h.win (by omega : l ≤ r) (by omega)).mean.trans
    (h.low (r+3) (by omega) (by omega) d)
  have hf (k) (hk : r+4 ≤ k) (hu : k ≤ r+4+2) : Below U ((A) k) (latch (!d)) (1/20) := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 3 ≤ k)
    exact (h.lose_late hh (by omega : l ≤ k) hu hb).mono
      (ratio_short h.gains.lock h.positive.le hl (by omega))
  refine ⟨h.toPrefix,by omega,hb,?_,hf⟩
  rcases (show c = d ∨ c = !d by cases c <;> cases d <;> simp) with rfl|rfl
  · exact hc
  exact (hc.not_ge (hf _ le_rfl (by omega)).mean).elim

end Contest

theorem Race.stopping (h : Race U w δ β y T a b η) (ha : 6000 ≤ r) (hb : r ≤ b) :
    ∃ m, 6000 ≤ m ∧ m ≤ r ∧ Prefix U w δ β y T a b η m ∧
      (m = r ∨ ∃ c, 1/20 < (M) ((A) m) (latch c)) := by
  by_cases hp : Low U w δ y r
  · exact ⟨r,ha,le_rfl,⟨h,hp,hb⟩,Or.inl rfl⟩
  unfold Low at hp
  push Not at hp
  let m := Nat.find hp
  obtain ⟨hl,hu,hd⟩ := Nat.find_spec hp
  refine ⟨m,hl,hu.le,⟨h,?_,hu.le.trans hb⟩,Or.inr hd⟩
  intro k hk hu' c
  by_contra! hn
  exact Nat.find_min hp hu' ⟨hk,hu'.trans hu,c,hn⟩

theorem Race.resolve (h : Race U w δ β y T a b η) (ha : 6000 ≤ r) (hb : r+9 ≤ b)
    (hr : l ≤ r) (he : 1 ≤ e*J^(r-l))
    (hc : ∀ m, 6000 ≤ m → m ≤ r+4 → Prefix U w δ β y T a b η m →
        Contest U w δ β y T a b η m n j l d x e) :
    ∃ m, m ≤ r+3 ∧ Decision U w δ β y T a b η m d := by
  obtain ⟨m,hm,hu,hp,hv⟩ := h.stopping (by omega : 6000 ≤ r+4) (by omega)
  have hh := hc m hm hu hp
  have ht := hh.by_time hr he
  exact ⟨m,ht,hh.decision hm (by omega) (hv.resolve_left (by omega))⟩

end Relay
end Calendar
end Competing
