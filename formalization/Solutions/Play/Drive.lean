module
public import Solutions.Play.Limits
public import Solutions.Observation.Bias
public import Solutions.Timed.Schedule

/-! A uniform drift is applied for one grid unit, ending before the compulsory dates. Its total size is normalized by the number of terms in the signal. -/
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

local notation "h₀" => P.limit n
local notation "fuel" => P.strength α
local notation "threshold" => P.cost α
local notation "ok" => P.success b α n
local notation "radius" => P.gain α b.N
local notation "stepv" => fun (B : ℝ) => B*Timing.root k₀*sp
local notation "adv" => |F₁ n₀ d| - |F₁ n₀ (!d)|

variable {h : P.Experiment η r} {ε : ℝ}
local notation "day" => Law h.scene.legal b μ t₁ X
local notation "pts" => fun u => X u
local notation "err" => fun w => Innovation.error Q b (X w)
local notation "won" => fun w => P.success b α n (X w)
local notation "act" => fun w => P.racing b (X w)
local notation "land" => fun w => P.landed b ρ d (X w)
local notation "normal₀" => fun w => P.sample b (X w)
local notation "conv" => budgets P.model.J.closed

variable {f : Bool → ℕ → ℝ} {g : ℕ → ℝ}
local notation "rs" => Signal.rawSum P.screen Q b z
local notation "sh" => Signal.impulse P.U d g
local notation "shift" => fun a => Signal.drift g d a
local notation "bound₁" => P.durationFactor * D^2 / R^2

local notation "cmp" => fun m => Relay.Comparison S.cycles P.delay m I₀ (W) (F₁) (cap)
local notation "norm₀" => M₁ * sd
local notation "size₀" => M₁ * R * sp
local notation "code₀" => programAt ξ₀
local notation "param" => (Tape.h code₀ (stage b.N):ℝ)
local notation "sched" => Machine.Timed.Regular S.cycles P.delay code₀ (stage b.N) n₀ I₀

open Machine
variable {G : Set ℝ}
local notation "reg" => P.regular b F
local notation "diff" => P.delta b
local notation "scale₁" => (n₀:ℝ)*√n₀
local notation "error₁" => (ℓ:ℝ)*(F*D)^2/Λ^2

variable {C K : ℝ}
local notation "D₁" => ((2*Timing.unit r₀:ℕ):ℝ)
local notation "λ₁" => (P.U.coeff d (P.U.receiver d false):ℝ)
local notation "sum₁" => C*(stage₀)*√n₀
local notation "unit₁" => sum₁/(k₀:ℝ)
local notation "size₁" => M₁*C*(stage₀)*sp
local notation "wide" => M₁*(R+C)+1
local notation "price₁" => P.durationFactor*(2/c)*C^2*D₁/λ₁^2
local notation "stay" => fun t => Timed.mark (Timed.fixed S.cycles P.delay d t)
local notation "mass₁" => Timed.mass (stay) (n₀/2) (3*n₀/4)


def drive (k : ℕ) (A : ℝ) (i : ℕ) := if k ≤ i ∧ i < 2*k then A / k else 0

theorem drive_small (k : ℕ) (hA : 0 ≤ A) (i : ℕ) : |drive k A i| ≤ A/k := by
  unfold drive
  split
  · rw [abs_of_nonneg (by positivity)]
  rw [abs_zero];positivity

theorem drive_before (A : ℝ) (hi : i < k) : drive k A i = 0 := by simp [drive,hi.not_ge]

theorem drive_sum (i k : ℕ) (A : ℝ) :
    ∑ j ∈ range i, drive k A j = ((min i (2*k)-k:ℕ):ℝ) * (A/k) := by
  have e : (range i).filter (fun j => k ≤ j ∧ j < 2*k) = Ico k (min i (2*k)) := by
    ext j
    simp only [mem_filter,mem_range,mem_Ico,lt_min_iff];tauto
  simp only [drive,← sum_filter,e,sum_const,Nat.card_Ico,nsmul_eq_mul]

theorem drive_bounds (hk : 0 < k) (hA : 0 ≤ A) (d a : Bool) (i : ℕ) :
    Signal.drift (drive k A) d a i ∈ Set.Icc (0:ℝ) A := by
  rw [Signal.drift,drive_sum]
  split
  · refine ⟨by positivity,?_⟩
    refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (show min i (2*k)-k ≤ k by omega))
      (by positivity : 0 ≤ A/k)).trans_eq ?_
    field_simp
  exact ⟨le_rfl,hA⟩

theorem drive_exact (hk : 0 < k) (hi : 2*k ≤ i) (A : ℝ) (d : Bool) :
    Signal.drift (drive k A) d d i = A := by
  rw [Signal.drift,ite_eq_left rfl,drive_sum,min_eq_right hi,show 2*k-k=k by omega]
  field_simp

local notation "path₁" => drive k₀ (sum₁)
local notation "push₁" => Signal.impulse P.U d (path₁)
local notation "move₁" => Signal.drift (path₁) d
local notation "fit" => P.within b R (move₁) z

theorem Scheduled.kpos (hs : P.Scheduled b) : 0 < k₀ := (by decide : 0 < 10).trans_le hs.big

theorem Scheduled.bias (hs : P.Scheduled b) (hc : 0 < C) (hf : fit)
    (hi : i < m₀) (a : Bool) :
    -size₀ ≤ W i a ∧ W i a ≤ size₀ + size₁ := by
  have hp := hs.ready.mult
  have hh := Timing.sigma_pos b.N_pos
  have hd := drive_bounds hs.kpos (by positivity : 0 ≤ sum₁) d a (i+1)
  have he : norm₀ * (sum₁) = size₁ := by rw [Timing.spread];ring
  have hl := mul_nonneg (by positivity : 0 ≤ norm₀) hd.1
  have hu := mul_le_mul_of_nonneg_left hd.2 (by positivity : 0 ≤ norm₀)
  have h₁ := abs_le.mp (hs.estimate hf hi a)
  constructor <;> linarith only [he,h₁,hl,hu]

theorem Scheduled.committed (hs : P.Scheduled b) (hf : fit)
    (hi : n₀/2 ≤ i) (hu : i < n₀) : size₁ - size₀ ≤ W i d := by
  have ht : 2*k₀ ≤ n₀/2 :=
    (Timing.grid (exp_large S) ((by decide : 4 ≤ 10).trans hs.big)).1
  have he := (abs_le.mp (hs.estimate hf (hu.trans_le hs.order.2) d)).1
  rw [drive_exact hs.kpos (ht.trans (hi.trans (Nat.le_succ _))),
    show norm₀ * (sum₁) = size₁ by rw [Timing.spread];ring] at he
  linarith only [he]

theorem Scheduled.obscured (hs : P.Scheduled b) (hf : fit)
    (hi : i < n₀) : |W i (!d)| ≤ size₀ := by
  simpa [Signal.drift] using hs.estimate hf (hi.trans_le hs.order.2) (!d)

theorem Scheduled.wide_enough (hs : P.Scheduled b) (hc : 0 < C) (hr : 0 < R)
    (hf : fit) (he : cap ≤ sp) (ht : stage₀ ≤ Timing.root k₀) :
    ∀ i, i < m₀ → ∀ a, |W i a| ≤ (stepv) (wide) - cap := by
  intro i hi a
  have hp := hs.ready.mult
  have hh := Timing.spread_pos b.N_pos hs.positive
  have hd := hs.bias hc hf hi a
  have h₁ : (1:ℝ) ≤ Timing.root k₀ := le_trans (by linarith [Nat.cast_nonneg (α := ℝ) (stage b.N)] :
    (1:ℝ) ≤ stage₀) ht
  have ha := mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ (M₁*R+1)*sp)
  have hb := mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ M₁*C*sp)
  have hn : 0 ≤ size₁ := by positivity
  rw [abs_le]
  constructor <;> linarith only [he,hd,ha,hb,hn]

theorem Scheduled.forced (hs : P.Scheduled b) (hc : 0 < C) (hr : 0 < R)
    (hf : fit) (he : cap ≤ sp) (ht : stage₀ ≤ Timing.root k₀)
    (hm : (n₀:ℝ) ≤ 16*(stage₀)*mass₁) (hC : 16*(4+2*M₁*R) ≤ M₁*C) :
    P.wins b 1 (wide) d z := by
  refine ⟨hs.wide_enough hc hr hf he ht,fun t hi hw => ?_⟩
  have hp := hs.ready.mult
  have hh := Timing.spread_pos b.N_pos hs.positive
  have hl := hw.tilted (d := d) hi (by positivity : 0 ≤ size₀)
    (fun _ h => (hs.bias hc hf (h.trans_le hs.order.2) d).1)
    (fun _ h => hs.obscured hf h)
    (fun _ ha hb => hs.committed hf ha (by omega))
  have hx := mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ M₁*C*sp)
  have hy := mul_le_mul_of_nonneg_right hC (by positivity : 0 ≤ (n₀:ℝ)*sp)
  rw [Timing.amp_eq]
  linarith only [hx,hy,hl,mul_le_mul_of_nonneg_left he (Nat.cast_nonneg n₀)]

end Plant
end Calendar
end Competing
