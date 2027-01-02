module
public import Solutions.Accumulator.Reader
public import Solutions.Assembly.Diminish

/-! The real working groups approach the program's rest vector uniformly over decoded inputs and observed startup offsets. -/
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

def QuietProgram (U : Logic.Table I) (z : I → ℚ) := ∀ e : ℝ, 0 < e →
  ∃ j, ∀ l, j ≤ l → ∀ f ∈ Set.Icc (0:ℝ) 1, ∀ t, ∀ arg : Machine.Analog,
    ∀ i, |boot U f t arg l i - (z i:ℝ)| ≤ e

theorem quiet_program (spec : Assembly.Spec I) :
    QuietProgram spec.program.table spec.rest := by
  intro e he
  obtain ⟨j,hj⟩ := spec.register_small he
  exact ⟨j,fun l hl f hf t arg i => (hj l hl i (boot_trace spec f t hf arg)).le⟩

variable {u₀ : I → ℚ}
namespace Prefix
variable (f : Prefix U w δ β y T a b η m)
include f

theorem input_row (hk : 6000 ≤ k) (hu : k ≤ m) :
    Around U ((A) k) Gate.input (1/2-β/w) η := by
  have hb := prior_bound (hu.trans f.within) f.horizon
  intro i hi
  have ht := f.course.input_pre f.single (by omega : 4000 ≤ k) hb
    (f.course.hot (by omega) (f.heat hk hu)) hi
  have he := f.errors k hk (hu.trans f.within) i
  have hh := clip_error (show |(Zₗ) k i - (1/2-β/w)| ≤ η by
    rw [ht,add_sub_cancel_left];linarith [f.pos])
  rw [read_of_mem f.course.input_mem] at hh
  exact hh

theorem outside_row (hk : startBy δ ≤ k) (hu : k ≤ m) :
    Group U ((A) k) Gate.outside 1 := by
  have he := f.early
  have hl := f.late
  exact fun i hi => f.course.outside_one (length_of (by omega : 4000 ≤ k))
    (prior_bound (hu.trans f.within) f.horizon) (mod_pair _ _) (f.bright hk hu) hi

theorem idle (hk : a+1+j ≤ k) (hu : k ≤ m) (hc : Blank U) (ha : AccurateThrough U η b)
    (hw : ∀ l, j ≤ l → ∀ f ∈ Set.Icc (0:ℝ) 1, ∀ t, ∀ arg : Machine.Analog,
      ∀ i, |boot U f t arg l i - (u₀ i:ℝ)| ≤ e) (hd : decay k ≤ e)
    (r : I) : Around U ((A) k) (work r) (u₀ r) (2*e) := by
  let t := k-(a+1)
  have ht : a+1+t = k := by unfold t;omega
  have hr := f.track hc t (by omega) r
  rw [ht] at hr
  have hp := ha.early f.pos.le (show t ≤ b by have := f.within;omega) (hu.trans f.within)
  have hh := hw t (by omega) initD (Logic.Table.mean_unit (legal _) _) initT (deviceInput w β) r
  intro i hi
  exact (combine_errors (hr i hi) hh).trans (by linarith [decay_pos k])

end Prefix

end Relay
end Calendar
end Competing
