module
public import Solutions.Play.Pay
public import Solutions.Fixed.Horizon
public import Solutions.Innovation.After
public import Solutions.Coupling.Launch

/-! Place the observation and the post-exit horizon strictly inside a single physical film. -/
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
open Innovation Memory.Calibration Colony Island Attempt Attempt.Short
open Filter Topology Real
namespace Plant
variable {P : Plant S} {η r : ℝ} {b : Budget} {h : P.Pilot η r}
variable {a i j k l s t u T : ℕ} {F : Finset ℕ} {d : Bool}
  {x : Row (2*P.n) (memory P.n) b.N}
  {z : Film (2*P.n) (memory P.n) b.N}
  {c C D K ρ ε : ℝ}

local notation "Q" => P.B.table.make P.ε P.θ
local notation "PopRow" => Row (2*P.n) (memory P.n) b.N
local notation "Stock" => Film (2*P.n) (memory P.n) b.N
local notation "ℓ" => period P.n
local notation "σ₀" => span P.n
local notation "α₀" => Empirical.start P.n
local notation "j₀" => rounds P.w
local notation "δ₀" => P.rawError b.N
local notation "β₀" => P.A.β b.alpha
local notation "r₀" => S.program.exponent
local notation "t₀" => P.date b.N
local notation "t₁" => P.duration b.N
local notation "k₀" => P.ticks b.N
local notation "m₀" => P.last b.N
local notation "W" => raw P.n P.δ P.ε b.N
local notation "G" => Scale.guard P.δ P.ε b.N
local notation "H" => h.duration b
local notation "s₀" => a+h.duration b
local notation "T₀" => h.endTime a b
local notation "μ" => reel h.scene.legal b.N (T₀)
local notation "x₀" => Short.unit b.N
local notation "X" => Empirical.actual Q b x z
local notation "Y" => Empirical.y Q b x z
local notation "V₀" => Empirical.v Q b x z
local notation "hit" => Attempt.any Q F a (s₀) b.K
local notation "τ" => Innovation.date Q F a (s₀) b.K
local notation "run₀" => Empirical.FromZero P.U P.w P.δ P.ε P.θ b x z a
local notation "run₁" => Empirical.FromOne P.U P.w P.δ P.ε P.θ b x z a i j
local notation "later" => Innovation.after Q b x (τ)
local notation "conv" => budgets P.model.J.closed

open Scale

theorem Scheduled.short (hs : P.Scheduled b) : (t₁:ℝ) ≤ P.durationFactor*b.N := by
  have hu : k₀ ≤ b.N := (Nat.div_le_self (Nat.log 2 b.N)
    (2*Timing.unit r₀)).trans (Nat.log_le_self 2 _)
  exact hs.duration.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hu) P.df_pos.le)

theorem Pilot.lengths (h : P.Pilot η r) :
    ∀ᶠ b in conv, P.duration b.N ≤ raw P.n P.δ P.ε b.N ∧
      2*Scale.guard P.δ P.ε b.N + 60*span P.n ≤ raw P.n P.δ P.ε b.N := by
  have hp := h.scene.rates.pos
  have hr := raw_lower P.n P.δ P.ε
  have ht := ((Upper.const P.df_pos.le).mul Upper.size).lt hr (by rw [zero_add];exact hp)
  have hv := (Upper.const (by norm_num : (0:ℝ) ≤ 2)).mul h.scene.rates.guard_upper
  rw [zero_add] at hv
  have hw := (Upper.const (show 0 ≤ 60*(span P.n:ℝ) by positivity)).lift (_root_.half_pos hp).le
  have hh := (hv.add hw).lt hr (half_lt_self hp)
  filter_upwards [h.ready.scheduled,(budgets.grow _).eventually ht,
    (budgets.grow _).eventually hh] with b hs hu hm
  exact ⟨Nat.cast_le.mp (hs.short.trans hu.le),by exact_mod_cast hm.le⟩

structure Cut {P : Plant S} {η r : ℝ} (h : P.Pilot η r) (a : ℕ) (b : Budget) : Prop where
  slice : Slice h.scene b.N b.K a (h.endTime a b)
  scheduled : P.Scheduled b
  space : P.duration b.N ≤ raw P.n P.δ P.ε b.N
  guard : 2*Scale.guard P.δ P.ε b.N + 60*span P.n ≤ raw P.n P.δ P.ε b.N
  small : 16*(period P.n:ℝ)*Short.unit b.N ≤ 1

theorem Pilot.cut (h : P.Pilot η r) (ha : warm P.n ≤ a) :
    ∀ᶠ b in conv, Cut h a b := by
  filter_upwards [h.slices a ha,h.ready.scheduled,h.lengths,
    (budgets.N _).eventually (eventually_ge_atTop (16*(period P.n:ℝ)))] with b hp hs hh hN
  refine ⟨hp,hs,hh.1,hh.2,?_⟩
  rw [Short.unit,← div_eq_mul_inv,div_le_one b.N_real];exact hN

variable {q : Cut h a b}

theorem Cut.time (q : Cut h a b) : (s₀) + t₁ ≤ T₀ := Nat.add_le_add_left q.space _

theorem Cut.pos (q : Cut h a b) (hf : F ⊆ range ℓ) (he : F.Nonempty) :
    1/2*x₀ ≤ (μ).pr (hit) := by
  have hu : (F.card:ℝ) ≤ ℓ := by exact_mod_cast ((card_le_card hf).trans_eq (card_range _))
  have hp : (1:ℝ) ≤ F.card := by exact_mod_cast card_pos.mpr he
  have hx := (Short.unit_pos b.N_pos).le
  have ht := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu
    (by norm_num : (0:ℝ) ≤ 16)) hx).trans q.small
  refine le_trans ?_ (q.slice.below hf)
  linarith only [mul_le_mul_of_nonneg_right ht (show 0 ≤ (F.card:ℝ)*x₀ by positivity),
    mul_le_mul_of_nonneg_right hp hx]

theorem Cut.positive (q : Cut h a b) (hf : F ⊆ range ℓ) (he : F.Nonempty) :
    0 < (μ).pr (hit) := (mul_pos (by norm_num : (0:ℝ) < 1/2)
      (Short.unit_pos b.N_pos)).trans_le (q.pos hf he)

theorem Pilot.Clear.valid (hZ : h.Clear a T b z) :
    Empirical.ValidRun P.U P.w P.δ P.ε P.θ P.κ η b T z :=
  ⟨hZ.run,S.program.gains,h.ready.tuned.tiny.le⟩

theorem shift_input (x : Row (2*P.n) (memory P.n) b.N)
    (z : Film (2*P.n) (memory P.n) b.N) (s : ℕ) :
    P.input b (Chance.shift s (Empirical.actual Q b x z)) =
      Relay.atTime (Empirical.y Q b x z) s := by
  funext t
  exact Empirical.reading (P := Q) b (Empirical.actual Q b x z (s+t))

end Plant
end Calendar
end Competing
