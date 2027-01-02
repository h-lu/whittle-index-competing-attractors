module
public import Solutions.Relay.Envelope

/-! A pathwise comparison criterion. A signed lead is required only on the interval of initial amplification. -/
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

structure Limits (U : Logic.Table I) (η : ℝ) (n j l : ℕ) (x e : ℝ) : Prop where
  order : n ≤ j
  after : j < l
  closed : η*(2*(U.R:ℝ))^n ≤ 1/100
  margin : 0 < x
  positive : 0 < e
  tiny : e*(U.S:ℝ)^(l-n) ≤ 1/20
  enough : e*(U.S:ℝ)^4 + e ≤ x*(U.S:ℝ)^(l-(j+1))

structure Contest (U : Logic.Table I) (w δ : ℚ) (β : ℝ) (y : ℕ → ℝ)
    (T a b : ℕ) (η : ℝ) (m n j l : ℕ) (d : Bool) (x e : ℝ) : Prop
    extends Prefix U w δ β y T a b η m, Limits U η n j l x e where
  time : a+18 ≤ n
  bound : ∀ k, n ≤ k → k ≤ m →
    |difference U (rows ((U.circuit.layout.board w δ).gates y) (k*period U.circuit.n))| + 21*η ≤ e
  lead : ∀ k, n ≤ k → k < l → k ≤ m →
    x + 21*η ≤ sgn d*difference U (rows ((U.circuit.layout.board w δ).gates y) (k*period U.circuit.n))
  opened : ∀ k, j ≤ k → k ≤ m →
    x + 21*η ≤ balance U (rows ((U.circuit.layout.board w δ).gates y) (k*period U.circuit.n))

theorem sgn_flip (d : Bool) : sgn (!d) = - sgn d := by cases d <;> norm_num [sgn,sign]

namespace Contest
variable (h : Contest U w δ β y T a b η m n j l d x e)
include h

theorem one : 1 ≤ J := by linarith [h.gains.lock]
theorem e_le : e ≤ 1 :=
  (le_mul_of_one_le_right h.positive.le (one_le_pow₀ h.one)).trans (h.tiny.trans (by norm_num))

theorem low_request (hk : n ≤ k) (hu : k ≤ m) (c : Bool) : (V) k c + 21*η ≤ e := by
  refine le_trans (add_le_add_left (min_le_right ..) _) ?_
  have he := h.bound k hk hu
  exact le_trans (add_le_add_left (le_abs_self _ |>.trans (sign_bound c (le_refl ((|(Dₖ) k|))))) _) he

theorem oppose (hk : n ≤ k) (hl : k < l) (hu : k ≤ m) :
    (V) k (!d) + 21*η ≤ 0 := by
  refine le_trans (add_le_add_left (min_le_right ..) _) ?_
  rw [sgn_flip,neg_mul]
  linarith [h.lead k hk hl hu,h.margin]

theorem support (hk : j ≤ k) (hl : k < l) (hu : k ≤ m) :
    x ≤ (V) k d - 21*η := by
  rw [le_sub_iff_add_le]
  exact le_min (h.opened _ hk hu) (h.lead k (h.order.trans hk) hl hu)

theorem buffer (hk : l ≤ k) (hu : k ≤ m) :
    -e ≤ (V) k d - 21*η := by
  rw [le_sub_iff_add_le]
  have ht := h.after.le.trans hk
  refine le_min (le_trans (by linarith [h.positive,h.margin]) (h.opened _ ht hu)) ?_
  have he := sign_bound d (show |(Dₖ) k| ≤ |(Dₖ) k| from le_rfl)
  linarith [(abs_le.mp he).1,h.bound k (h.order.trans ht) hu]

theorem gradual (hk : n ≤ k) (hu : k+3 ≤ m) (c : Bool) :
    Below U ((A) (k+3)) (latch c) (ceilingVal J e (k-n)) := by
  have he := h.early
  have ht := h.time
  induction k, hk using Nat.le_induction with
  | base =>
    intro i hi
    rw [h.shut h.closed (by omega) hu (by omega) c i hi,ceilingVal,Nat.sub_self,pow_zero,mul_one,sub_self]
  | succ k hk ih =>
    rw [Nat.succ_sub hk]
    exact (h.feedback (by omega : a+18 ≤ k) hu c).upper.grow h.gains (legal _)
      (ih (by omega)) (h.low_request hk (by omega) c) h.positive.le

theorem slow (hk : 6000 ≤ k) (hl : k ≤ l+3) (hu : k ≤ m) (c : Bool) :
    (M) ((A) k) (latch c) ≤ 1/20 := by
  rcases le_or_gt k (n+3) with hh|hh
  · rw [(h.shut h.closed hk hu (by omega) c).avg];norm_num
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 3 ≤ k)
  apply (h.gradual (by omega : n ≤ k) hu c).mean.trans
  unfold ceilingVal
  exact le_trans (sub_le_self _ h.positive.le)
    ((mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h.one (by omega)) h.positive.le).trans h.tiny)

end Contest

end Relay
end Calendar
end Competing
