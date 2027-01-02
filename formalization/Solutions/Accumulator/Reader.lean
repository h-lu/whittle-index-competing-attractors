module
public import Solutions.Accumulator.Work

/-! Time shift from the ideal powered trace to the absolute calendar. Instantiate the reading specification by the compiled finite array. -/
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

open Machine

def deviceInput (w : ℚ) (β : ℝ) : Analog :=
  ⟨Calendar.read (β/w),read_le _⟩

def boot (U : Logic.Table I) (f t : ℝ) (arg : Analog) :=
  ideal U.P (port f 1) (port t arg.val)

structure Reader (U : Logic.Table I) (c : ℕ) : Prop where
  size : 8 ≤ c
  blank : Blank U
  sees : ∀ f ∈ Set.Icc (0:ℝ) 1, ∀ t, ∀ arg : Analog, ∀ d k l q, 3*c ≤ l → l ≤ k+q → k ≤ l+q →
    Timed.Holds c (q+3) arg k d →
    decay (k/c+q) ≤ boot U f t arg l (U.P.out d) ∧ boot U f t arg l (U.P.out (!d)) = 0

theorem boot_trace (spec : Assembly.Spec I) (f t : ℝ) (hf : f ∈ Set.Icc (0:ℝ) 1) (arg : Analog) :
    spec.Powered (boot spec.program.table f t arg) (port f 1) (port t arg.val) arg := by
  refine ⟨(spec.law_iff ..).2 ?_,fun _ => rfl,hf,fun _ => rfl,fun _ => rfl⟩
  intro k i
  rfl

theorem reader {spec : Assembly.Spec I} (h : Assembly.Accurate spec) :
    Reader spec.program.table spec.cycles :=
  ⟨spec.cycles_size,fun _ => rfl,fun f hf t arg _ _ _ _ hl hu hv =>
    (boot_trace spec f t hf arg).shifted h hl hu hv⟩

def offset (δ : ℚ) := startBy δ + 1
def settledBy (δ : ℚ) (r : ℕ) := 8*(offset δ + r + 10)

theorem discounted (hs : 8 ≤ r) (hk : settledBy δ r ≤ k) :
    4*factor δ * decay k ≤ decay (k/r+offset δ) := by
  have ht : k/r+offset δ+(2+(startBy δ + 6)) ≤ k := by
    have hh := Nat.div_mul_le_self k r
    have he := Nat.mul_le_mul_left (k/r) hs
    unfold settledBy offset at *;omega
  have hh := decay_anti ht
  apply le_trans (mul_le_mul_of_nonneg_left hh (by have := factor_pos δ;positivity))
  rw [decay,pow_add,factor,show (4:ℝ) = 2^2 by norm_num,← pow_add,mul_left_comm]
  rw [show (1/2:ℝ)^(2+(startBy δ+6)) = decay (2+(startBy δ+6)) by rfl,decay_cancel,mul_one]
  exact le_rfl

def AccurateThrough (U : Logic.Table I) (η : ℝ) (b : ℕ) :=
  2*η*((U.P.sensitivity:ℝ)+1)^b ≤ decay b/8

theorem AccurateThrough.early (h : AccurateThrough U η b) (he : 0 ≤ η) (hl : l ≤ b) (hk : k ≤ b) :
    2*η*D₀^l ≤ decay k/8 :=
  (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (sensitivity U) hl) (by positivity)).trans
    (h.trans (by gcongr;exact decay_anti hk))

theorem Prefix.certain (f : Prefix U w δ β y T a b η m) (ha : Reader U r)
    (he : AccurateThrough U η b) (hm : Margin η k)
    (hk : settledBy δ r ≤ k) (hu : k < m)
    (hh : Timed.Holds r (offset δ+3) (deviceInput w β) k d) :
    |gval U ((A) (k+1)) d - (uₖ) k d| ≤ 2*η ∧ |gval U ((A) (k+1)) (!d)| ≤ 2*η := by
  have hl := f.late
  have hw : a+1 ≤ offset δ := by unfold offset;omega
  have hs := ha.size
  have hv : a+5 ≤ k := by unfold settledBy at hk;omega
  let t := k-(a+1)
  have ht : a+1+t = k := by unfold t;omega
  have hp := ha.sees initD (Logic.Table.mean_unit (legal _) _) initT (deviceInput w β) d k t (offset δ)
    (by unfold settledBy at hk;omega) (by omega) (by omega) hh
  have hr (c) : |(M) ((A) k) (work (U.P.out c)) -
      boot U initD initT (deviceInput w β) t (U.P.out c)| ≤ decay k/8 := by
    have hh' := (f.track ha.blank t (by omega) (U.P.out c)).mean
    rw [ht] at hh'
    exact hh'.trans (he.early f.pos.le (by have := f.within;omega) (hu.le.trans f.within))
  apply f.output hv hu hm
  · have hx := (discounted hs hk).trans hp.1
    have hj := mul_le_mul_of_nonneg_right (by unfold factor;exact one_le_pow₀ (by norm_num) :
      1 ≤ factor δ) (decay_pos k).le
    linarith only [hx,hj,decay_pos k,(abs_le.mp (hr d)).1]
  have ht' := hr (!d)
  rw [hp.2,sub_zero] at ht'
  exact (le_abs_self _).trans ht'

end Relay
end Calendar
end Competing
