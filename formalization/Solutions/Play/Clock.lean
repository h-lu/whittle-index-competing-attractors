module
public import Solutions.Observation.Arrival
public import Solutions.Fixed.Outcome
public import Solutions.Timing.Control
public import Solutions.Timing.Tail
public import Solutions.Signal.Discrepancy
public import Solutions.Signal.Impulse

/-! The observation dates and functions for the single plant. The argument of the program is computed from the implemented quota. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset
open scoped Classical
namespace Competing
open Memory

open Candidate

namespace Calendar
open Assembly
variable {I : Type} [Fintype I] {S : Spec I}

open Innovation Memory.Calibration Colony
namespace Plant
variable {P : Plant S} {η r : ℝ} {b : Budget}
local notation "Q" => P.B.table.make P.ε P.θ
local notation "PopRow" => Row (2*P.n) (memory P.n) b.N
local notation "ℓ" => period P.n

open Filter Topology Real
variable {Ω : Type} {μ : Chance Ω} {T i j k t a n : ℕ} {c u A B D F R Λ ρ α : ℝ}
  {X : Ω → ℕ → Row (2*P.n) (memory P.n) b.N} {z : ℕ → Row (2*P.n) (memory P.n) b.N}
  {d : Bool}

section

def ticks (_ : Plant S) (N : ℕ) := Timing.index S.program.exponent N
def count (P : Plant S) (N : ℕ) := Timing.cut S.program.exponent (P.ticks N)
def last (P : Plant S) (N : ℕ) := Timing.horizon S.program.exponent (P.ticks N)
def stop (P : Plant S) (N : ℕ) := Timing.deadline S.program.exponent (P.ticks N)
def date (P : Plant S) (N : ℕ) := P.last N * period P.n
def duration (P : Plant S) (N : ℕ) := (P.last N + 1) * period P.n
def rawError (P : Plant S) (N : ℕ) := Timing.error N (P.ticks N)
def tolerance (P : Plant S) := Relay.allowance P.U P.w P.δ P.ε P.θ
def tol (P : Plant S) (N : ℕ) := P.tolerance*P.rawError N
def rate (P : Plant S) := Relay.stepFee P.U P.w P.δ P.ε P.θ S.cycles
def load (P : Plant S) (q : ℝ) := Relay.deviceInput P.w (P.A.β q)
def delay (P : Plant S) := Relay.offset P.δ+3

def field (P : Plant S) (q : ℝ) := P.C.trace Logic.Table.lit P.w P.δ P.ε P.θ q

def base (P : Plant S) (q : ℝ) (d : Bool) :=
  Relay.goal P.U P.w P.δ P.ε P.θ q d

def landed (P : Plant S) (b : Budget) (ρ : ℝ) (d : Bool)
    (z : ℕ → Row (2*P.n) (memory P.n) b.N) :=
  ‖Empirical.point b (z (P.date b.N)) - P.base b.alpha d‖ ≤ ρ

def input (P : Plant S) (b : Budget) (z : ℕ → Row (2*P.n) (memory P.n) b.N) :=
  fun t => P.A.y b.alpha (Empirical.point b (z t))

def signal (P : Plant S) (b : Budget) (z : ℕ → Row (2*P.n) (memory P.n) b.N)
    (k : ℕ) (d : Bool) :=
  P.multiplier * Signal.running P.B P.ε P.θ P.U.coeff d
    (Innovation.error (P.B.table.make P.ε P.θ) b z) (k+1)

def finalRow (P : Plant S) (b : Budget) (z : ℕ → Row (2*P.n) (memory P.n) b.N) :=
  Relay.sample P.U P.w P.δ (P.input b z) S.cycles

def sample (P : Plant S) (b : Budget) (z : ℕ → Row (2*P.n) (memory P.n) b.N) :=
  statistic P.screen (P.B.table.make P.ε P.θ) b
    (triangle P.multiplier (P.count b.N) (period P.n)) (P.count b.N*period P.n) z

def live (P : Plant S) (b : Budget) (z : ℕ → Row (2*P.n) (memory P.n) b.N) :=
  ∃ a, Relay.Race P.U P.w P.δ (P.A.β b.alpha) (P.input b z) (P.duration b.N)
      a (P.last b.N) (P.tol b.N)

def racing (P : Plant S) (b : Budget) (z : ℕ → Row (2*P.n) (memory P.n) b.N) :=
  P.live b z ∧ Small (P.B.table.make P.ε P.θ) b (P.duration b.N) (P.rawError b.N) z

end


local notation "r₀" => S.program.exponent
local notation "k₀" => P.ticks b.N
local notation "n₀" => P.count b.N
local notation "m₀" => P.last b.N
local notation "t₀" => P.date b.N
local notation "t₁" => P.duration b.N
local notation "j₀" => Timing.reveal r₀ k₀
local notation "l₀" => Timing.finish r₀ k₀
local notation "u₀" => P.stop b.N
local notation "β₀" => P.A.β b.alpha
local notation "ξ₀" => P.model.ξ b.alpha
local notation "I₀" => P.load b.alpha
local notation "δ₀" => P.rawError b.N
local notation "η₀" => P.tol b.N
local notation "Y" => P.input b z
local notation "M₁" => P.multiplier
local notation "W" => P.signal b z
local notation "F₁" => P.finalRow b z
local notation "Z" => P.sample b z
local notation "e₀" => Innovation.error Q b z
local notation "V₀" => fun t => Empirical.point b (z t)
local notation "amp" => Timing.amp b.N n₀
local notation "sd" => Timing.σ b.N
local notation "sp" => Timing.spread b.N n₀
local notation "cap" => P.rate*η₀
local notation "stage₀" => (stage b.N:ℝ)+3

theorem tolerance_one (P : Plant S) : 1 ≤ P.tolerance := Relay.allowance_one ..

theorem exp_large (S : Spec I) : 1 ≤ S.program.exponent := Timing.grid_rate _

theorem ticks_grow (P : Plant S) : Tendsto P.ticks atTop atTop :=
  Timing.index_large (exp_large S)

theorem count_grow (P : Plant S) : Tendsto P.count atTop atTop :=
  Timing.cut_large (exp_large S)

theorem raw_zero (P : Plant S) : Tendsto P.rawError atTop (𝓝 0) :=
  Timing.error_zero (exp_large S)

theorem tol_zero (P : Plant S) : Tendsto P.tol atTop (𝓝 0) := by
  simpa only [mul_zero] using! (P.raw_zero.const_mul P.tolerance)

theorem Ready.path (h : P.Ready) (z : ℕ → PopRow) :
    Relay.Physical P.U P.w P.δ P.ε P.θ b.alpha (P.input b z)
      (fun t => Empirical.point b (z t)) (Innovation.error Q b z) :=
  ⟨Signal.empirical h.built b z,rfl⟩

theorem Ready.small (h : P.Ready) : (P.δ:ℝ) ≤ P.w/20 := by
  exact_mod_cast h.tuned.room.rate.le

theorem Ready.ratio (h : P.Ready) (hb : b.alpha ∈ P.model.J.closed) :
    β₀ / P.w ∈ Set.Icc (0:ℝ) 1 := by
  have hw : 0 < (P.w:ℝ) := Rat.cast_pos.mpr h.tuned.width
  have he := h.beta hb
  exact ⟨div_nonneg he.1 hw.le,(div_le_iff₀ hw).mpr (by linarith [he.2,h.small])⟩

theorem Ready.loaded (h : P.Ready) (hb : b.alpha ∈ P.model.J.closed) :
    Machine.Loaded I₀ P.h ξ₀ := by
  refine ⟨(P.model.bijective h.control.interval).1 hb,?_⟩
  change Calendar.read (β₀/P.w) = _
  rw [read_of_mem (h.ratio hb),h.input]
  field_simp

end Plant
end Calendar
end Competing
