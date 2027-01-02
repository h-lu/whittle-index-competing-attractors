module
public import Solutions.Play.Drive

/-! Bound the likelihood cost of the physical drift uniformly over every implemented quota in the closed band. -/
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

local notation "path₁" => drive k₀ (sum₁)
local notation "push₁" => Signal.impulse P.U d (path₁)
local notation "move₁" => Signal.drift (path₁) d
local notation "fit" => P.within b R (move₁) z


theorem receiver_pos (P : Plant S) (d : Bool) :
    0 < (P.U.coeff d (P.U.receiver d false):ℝ) :=
  Rat.cast_pos.mpr (P.U.positive_copy (P.U.group_receiver ..))

theorem Scheduled.horizon (hs : P.Scheduled b) : (n₀:ℝ) ≤ D₁ * k₀ :=
  (Nat.cast_le.mpr hs.order.2).trans (Timing.horizon_size (N := b.N) (exp_large S) hs.kpos).1

theorem Scheduled.drive_square (hs : P.Scheduled b) (C : ℝ) :
    (C*(stage₀)*√n₀/k₀/λ₁)^2 * k₀ ≤ C^2*D₁/λ₁^2*(stage₀)^2 := by
  have hp := P.receiver_pos d
  have hk := hs.kpos
  rw [div_pow,div_pow,mul_pow,sq_sqrt (Nat.cast_nonneg _)]
  field_simp
  linarith only [mul_le_mul_of_nonneg_left hs.horizon (sq_nonneg C)]

theorem Scheduled.drive_price (hs : P.Scheduled b) (C : ℝ) (hc : 0 < c) :
    t₁ * (2/c*(C*(stage₀)*√n₀/k₀/λ₁)^2) ≤ P.durationFactor*(2/c)*C^2*D₁/λ₁^2*(stage₀)^2 := by
  have hp := P.df_pos
  have ht := mul_le_mul_of_nonneg_right hs.duration (by positivity :
    0 ≤ 2/c*(C*(stage₀)*√n₀/k₀/λ₁)^2)
  have hu := mul_le_mul_of_nonneg_left (hs.drive_square (d := d) C) (by positivity :
    0 ≤ P.durationFactor*(2/c))
  simp only [div_eq_mul_inv] at ht hu ⊢
  linarith only [ht,hu]

theorem drive_bound (hc : 0 < C) (i : ℕ) : |push₁ i| ≤ unit₁ / λ₁ :=
  Signal.cost_impulse (drive_small _ (by positivity : 0 ≤ sum₁)) _

theorem Scheduled.drive_room (hs : P.Scheduled b)
    (hc : 0 < C) (hk : (stage b.N + 3)^2 ≤ k₀)
    (hu : √(C^2*D₁/λ₁^2) * sd ≤ c) (i : ℕ) :
    |push₁ i / √b.N| ≤ c := by
  have hk' : (stage₀)^2 ≤ (k₀:ℝ) := by exact_mod_cast hk
  have hm := (hs.drive_square (d := d) C).trans
    (mul_le_mul_of_nonneg_left hk' (by positivity))
  have he := le_of_mul_le_mul_right hm (Nat.cast_pos.mpr hs.kpos)
  have hh : unit₁ / λ₁ ≤ √(C^2*D₁/λ₁^2) := le_sqrt_of_sq_le he
  rw [abs_div,abs_of_nonneg (sqrt_nonneg _),div_eq_mul_inv]
  exact (mul_le_mul_of_nonneg_right ((drive_bound hc i).trans hh) (Timing.sigma_pos b.N_pos).le).trans hu

theorem Ready.drive_room (h : P.Ready) (hc : 0 < C) (hh : 0 < c) :
    ∀ᶠ b in conv, ∀ i,
      |Signal.impulse P.U d (drive (P.ticks b.N)
        (C*((stage b.N:ℝ)+3)*√(P.count b.N))) i / √b.N| ≤ c := by
  have ht := sd_zero.const_mul (√(C^2*D₁/λ₁^2))
  rw [mul_zero] at ht
  filter_upwards [h.scheduled,(budgets.grow _).eventually (Timing.stage_power (exp_large S) 2),
    (budgets.grow _).eventually (ht.eventually (ge_mem_nhds hh))] with b hb hk hu
  exact hb.drive_room hc hk hu

end Plant
end Calendar
end Competing
