module
public import Solutions.Play.Tail

/-! Two-sided control of the raw innovation prefixes at the square-root scale, under both the original law and the tilted law. -/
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


def bounded (P : Plant S) (D : ℝ) :=
  0 < D ∧ ∀ a i j, |view P.screen P.A a (i+1) j| ≤ D

theorem bounded_by (P : Plant S) : ∃ D, P.bounded D :=
  Signal.uniform_view (P := P.B.table.make P.ε P.θ) P.repeat_screen (length_pos _)

def within (P : Plant S) (b : Budget) (R : ℝ) (f : Bool → ℕ → ℝ)
    (z : ℕ → Row (2*P.n) (memory P.n) b.N) :=
  ∀ a i, i < P.last b.N →
    |Signal.rawSum P.screen (P.B.table.make P.ε P.θ) b z a (period P.n) (i+1) - f a (i+1)|
      ≤ R * √(P.count b.N)

theorem choose_max (P : Plant S) (D : ℝ) (he : 0 < ε) :
    ∃ R : ℝ, 0 < R ∧ P.durationFactor * D^2 / R^2 ≤ ε := by
  let c := P.durationFactor * D^2 / ε
  have hc : 0 ≤ c := by have := P.df_pos;unfold c;positivity
  have hp : 0 < 1+c := by linarith
  refine ⟨1+c,hp,?_⟩
  rw [div_le_iff₀ (by positivity),← div_le_iff₀' he]
  exact le_trans (by linarith : c ≤ 1+c) (le_self_pow₀ (by linarith) (by decide : (2:ℕ) ≠ 0))

theorem Scheduled.price_max (hs : P.Scheduled b) (hR : 0 < R) (D : ℝ) :
    t₁ * D^2 / (R*√n₀)^2 ≤ P.durationFactor * D^2 / R^2 := by
  have hp : 0 < (n₀:ℝ) := Nat.cast_pos.mpr hs.positive
  have hl := hs.duration.trans
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hs.order.1) P.df_pos.le)
  rw [mul_pow R,sq_sqrt hp.le,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right hl (show 0 ≤ D^2*R^2 by positivity)]

theorem Scheduled.maximum (hs : P.Scheduled b) (hx : day) (hd : P.bounded D) (hr : 0 < R) :
    μ.pr (fun w => ¬P.within b R (fun _ _ => 0) (X w)) ≤ 2*bound₁ := by
  have hp := hs.positive
  let bad := fun a w => ∃ t, t ≤ t₁ ∧ R*√n₀ ≤
    |Chance.partialSum X (rawStep (Q) b (fun i => view P.screen P.A a (i+1))) t w|
  have hh (a) : μ.pr (bad a) ≤ bound₁ :=
    (hx.maximal (fun i _ => hd.2 a i) (by positivity : 0 < R*√n₀)).trans (hs.price_max hr D)
  refine le_trans (μ.cover (q := bad false) (r := bad true) ?_) (by linarith only [hh false,hh true])
  intro w hn
  unfold within at hn
  push Not at hn
  obtain ⟨a,i,hi,hf⟩ := hn
  rw [sub_zero] at hf
  have he : bad a w :=
    ⟨(i+1)*ℓ,Nat.mul_le_mul_right _ (show i+1 ≤ m₀+1 by omega),hf.le⟩
  cases a <;> simp [he]

theorem Scheduled.tilt_max (hs : P.Scheduled b) (hx : day) (hd : P.bounded D) (hr : 0 < R)
    (hc : Margin h.scene.legal c) (hv : ∀ i, |sh i/√b.N| ≤ c) :
    (tilt hx hc hv).law.pr (fun w => ¬P.within b R (shift) (X w)) ≤ 2*bound₁ := by
  let ν := (tilt hx hc hv).law
  have hp := hs.positive
  let bad := fun a w => ∃ l, l*ℓ ≤ t₁ ∧ R*√n₀ ≤
    |Signal.rawSum P.screen (Q) b (X w) a (ℓ) l - (shift) a l|
  have hh (a) : ν.pr (bad a) ≤ bound₁ :=
    (Signal.shift_max (w := P.w) (δ := P.δ) (a := a) hx hc hv (hd.2 a)
      (by positivity : 0 < R*√n₀)).trans (hs.price_max hr D)
  refine le_trans (ν.cover (q := bad false) (r := bad true) ?_) (by linarith only [hh false,hh true])
  intro w hn
  unfold within at hn
  push Not at hn
  obtain ⟨a,i,hi,hf⟩ := hn
  have he : bad a w :=
    ⟨i+1,Nat.mul_le_mul_right _ (show i+1 ≤ m₀+1 by omega),hf.le⟩
  cases a <;> simp [he]

end Plant
end Calendar
end Competing
