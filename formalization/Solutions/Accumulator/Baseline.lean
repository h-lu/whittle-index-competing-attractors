module
public import Solutions.Accumulator.Idle

/-! Uniform estimates on the nondeciding interval. A single transient bound works for every permitted analog input. -/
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

variable {g' : Bool → Gate I}
local notation "uₖ" => fun k d => Signal.u U d ((A) k)
local notation "tₖ" => fun k d => tval U ((A) k) d

local notation "D₀" => ((U.P.sensitivity:ℝ)+1)
local notation "initD" => Circuit.avg C ((A) (a+1)) (ready 0)
local notation "initT" => Circuit.avg C ((A) (a+1)) tape

variable {rest : I → ℚ}

def Relaxed (U : Logic.Table I) (rest : I → ℚ) (δ : ℚ) (s : ℕ) (e : ℝ) :=
  startBy δ + 22 ≤ s ∧ factor δ * decay s ≤ e ∧
  ∀ l, s ≤ l + offset δ → ∀ f ∈ Set.Icc (0:ℝ) 1, ∀ t, ∀ arg : Machine.Analog, ∀ i,
    |boot U f t arg l i - (rest i:ℝ)| ≤ e

theorem relaxed (hq : QuietProgram U rest) (δ : ℚ) (he : 0 < e) :
    ∃ s, Relaxed U rest δ s e := by
  obtain ⟨j,hj⟩ := hq e he
  obtain ⟨k,hk⟩ := Assembly.Spec.decay_small (div_pos he (factor_pos δ))
  refine ⟨startBy δ+22+k+j+offset δ,by omega,?_,fun l hl => hj l (by omega)⟩
  exact (mul_le_mul_of_nonneg_left (decay_anti (by omega : k ≤ startBy δ+22+k+j+offset δ))
    (factor_pos δ).le).trans ((lt_div_iff₀' (factor_pos δ)).mp hk).le

structure Approach (U : Logic.Table I) (w δ : ℚ) (β : ℝ) (y : ℕ → ℝ) (T a b : ℕ)
    (η : ℝ) (m : ℕ) (rest : I → ℚ) (s : ℕ) (e : ℝ) : Prop extends Prefix U w δ β y T a b η m where
  relaxed : Relaxed U rest δ s e
  closed : η*(2*(U.R:ℝ))^m ≤ 1/100
  slack : Margin η m
  blank : Blank U
  settled : Logic.Quiet U.P rest
  accurate : AccurateThrough U η b
  quota : β/w ∈ Set.Icc (0:ℝ) 1

namespace Approach
variable (h : Approach U w δ β y T a b η m rest s e)
include h

theorem start : a+22 ≤ s := by have := h.late;have := h.relaxed.1;omega

theorem discount (hk : s ≤ k) : decay k ≤ e ∧ factor δ * decay k ≤ e := by
  have hh := (mul_le_mul_of_nonneg_left (decay_anti hk) (factor_pos δ).le).trans h.relaxed.2.1
  exact ⟨(le_mul_of_one_le_left (decay_pos k).le
    (show 1 ≤ factor δ from one_le_pow₀ (by norm_num))).trans hh,hh⟩

theorem nonneg : 0 ≤ e := (decay_pos _).le.trans (h.discount le_rfl).1

theorem tiny (hk : s ≤ k) (hu : k ≤ m) :
    η ≤ e ∧ k*η ≤ e ∧ (k:ℝ)^2*η ≤ e ∧ ((k:ℝ)+1)^2*η ≤ e := by
  have hh := (h.slack.earlier h.pos.le hu).trans (h.discount hk).1
  have hv := h.pos
  have ha := mul_nonneg (Nat.cast_nonneg (α := ℝ) k) hv.le
  have hb := mul_nonneg (sq_nonneg (k:ℝ)) hv.le
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

theorem clock_mean (hk : s ≤ k) (hu : k ≤ m) :
    Below U ((A) k) clock e := by
  have ha := h.early;have hs := h.start
  have ht : η*(2*R)^k ≤ 1/100 :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith [h.gains.rate] : 1 ≤ 2*R) hu)
      h.pos.le).trans h.closed
  rw [mul_pow] at ht
  have hh := mul_le_mul_of_nonneg_right ht (decay_pos k).le
  rw [show η*(2^k*R^k)*decay k = 2^k*decay k*(η*R^k) by ring,decay_cancel] at hh
  exact (h.clock_upper (by omega : 6000 ≤ k) hu).mono (by linarith [(h.discount hk).1,h.pos,h.nonneg])

theorem weight_mean (hk : s ≤ k) (hu : k ≤ m) : Below U ((A) k) weight (3*e) :=
  (h.weight_upper (by have := h.start;omega : a+5 ≤ k) hu).mono
    (by linarith [(h.discount hk).2,(h.tiny hk hu).1])

theorem working (hk : s ≤ k) (hu : k ≤ m) (r : I) :
    Around U ((A) k) (work r) (rest r) (2*e) := by
  have hl := h.late
  have hs := h.start
  exact h.idle (j := k-(a+1)) (by omega) hu h.blank h.accurate
    (fun _ hh => h.relaxed.2.2 _ (by unfold offset;omega)) (h.discount hk).1 r

end Approach

end Relay
end Calendar
end Competing
