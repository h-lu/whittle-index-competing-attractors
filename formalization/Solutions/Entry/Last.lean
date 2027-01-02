module
public import Solutions.Entry.Start
public import Solutions.Observation.Held

/-! A deterministic final segment with complete periods, following a quiet interval of reservoir draws. -/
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

local notation "hit₀" => Attempt.any Q (range ℓ) a (s₀) b.K
local notation "hit₁" => Attempt.any Q (singleton j) a (s₀) b.K
local notation "τ₀" => Innovation.date Q (range ℓ) a (s₀) b.K
local notation "τ₁" => Innovation.date Q (singleton j) a (s₀) b.K
local notation "X₀" => Innovation.after Q b x (τ₀)
local notation "X₁" => Innovation.after Q b x (τ₁)
local notation "clip₀" => Chance.shift t (X)
local notation "quiet₀" => Small Q b t₁ δ₀
local notation "clear₀" => h.Clear a (T₀) b z
local notation "near₀" => Signal.amplify h.ready.built * P.tol b.N ≤ ρ

local notation "start₀" => fun f => Empirical.FromZero P.U P.w P.δ P.ε P.θ b x f a
local notation "start₁" => fun f => Empirical.FromOne P.U P.w P.δ P.ε P.θ b x f a i j
local notation "clean" => h.Clear a (T₀) b
local notation "pr₀" => Chance.pr (μ) (hit₀)
local notation "pr₁" => Chance.pr (μ) (hit₁)

open Background
variable {N : ℕ}
local notation "J₁" => half P.n
local notation "R₀" => Colony.residue P.n 0
local notation "R₁" => Colony.residue P.n (half P.n)
local notation "prime₁" => Empirical.FromOne P.U P.w P.δ P.ε P.θ b x z a 0 J₁
local notation "last₀" => Relay.extent P.n P.δ
local notation "time₀" => (s₀) - (last₀)
local notation "pad" => (s₀) - W
local notation "B₀" => P.rawError N
local notation "ξ₀" => P.tol N
local notation "end₀" => Chance.shift (time₀) (X)
local notation "trail" => Relay.atTime (Y) (time₀)
local notation "quiet₁" => Small Q b (last₀) B₀ (end₀)
local notation "other₁" => Attempt.any Q (singleton J₁) a (s₀) b.K
local notation "except" => Noise.alarm Q R₁ a (s₀) false b.K z
local notation "record" => fun t => Empirical.point b ((end₀) t)
local notation "error₀" => Innovation.error Q b (end₀)


structure Last {P : Plant S} {η r : ℝ} (h : P.Pilot η r)
    (a : ℕ) (b : Budget) (N : ℕ) (ρ : ℝ) : Prop extends Cut h a b where
  multiple : a ≡ 0 [MOD period P.n]
  far : Relay.extent P.n P.δ ≤ Scale.guard P.δ P.ε b.N
  mild : Relay.Mild P.U P.w P.δ P.ε P.θ (P.rawError N)
  accurate : Signal.amplify h.ready.built * P.tol N ≤ ρ

theorem Pilot.last (h : P.Pilot η r) (ha : warm P.n ≤ a)
    (hm : a ≡ 0 [MOD ℓ]) (hr : 0 < ρ) :
    ∃ N : ℕ, ∀ᶠ b in conv, Last h a b N ρ := by
  obtain ⟨N,hh,he⟩ := (h.ready.mild.and (h.ready.precise hr)).exists
  refine ⟨N,?_⟩
  filter_upwards [h.cut ha,(budgets.grow _).eventually (h.scene.rates.large.eventually
    (eventually_ge_atTop (last₀)))] with b hc hd
  exact ⟨hc,hm,hd,hh,he⟩

def shelteredEnd {P : Plant S} {η r : ℝ} (h : P.Pilot η r) (a : ℕ) (b : Budget)
    (z : Film (2*P.n) (memory P.n) b.N) :=
  ∀ t, a+h.duration b - raw P.n P.δ P.ε b.N ≤ t → t < a+h.duration b →
    |Background.Z (P.B.table.make P.ε P.θ) z t| ≤ (P.δ:ℝ)/100

namespace Last
variable (f : Last h a b N ρ)
include f

theorem width : W ≤ H := f.slice.broad

theorem pad_le : a ≤ pad := by have := f.width;omega

theorem add : time₀ + last₀ = s₀ := by have := f.far;have := f.guard;have := f.width;omega

theorem buffer : pad + G ≤ time₀ := by
  have := f.far;have := f.guard;have := f.width;omega

omit f in
theorem length : σ₀ < last₀ :=
  lt_of_le_of_lt (by omega : σ₀ ≤ 3*σ₀) (Relay.extent_large ..)

theorem phase : time₀ ≡ 0 [MOD ℓ] := by
  have hh : H ≡ 0 [MOD ℓ] := by
    rw [Nat.modEq_zero_iff_dvd,Pilot.duration,Short.horizon]
    exact dvd_mul_of_dvd_right (dvd_add (dvd_mul_right ..)
      (dvd_mul_of_dvd_right (Nat.modEq_zero_iff_dvd.mp (Calendar.multiple P.n)) _)) _
  apply (Relay.extent_phase P.n P.δ).add_right_cancel
  rw [f.add]
  exact f.multiple.add hh

theorem bad : (μ).pr (fun z => ¬shelteredEnd h a b z) ≤ x₀^2 := by
  have hs : 0 < a := (by have := span_pos P.n;unfold warm;omega : 0 < warm P.n).trans_le f.slice.start
  have hw := f.width
  have ht : pad-1+W ≤ T₀ := by rw [Pilot.endTime];omega
  have hu := Noise.outside h.scene.legal b.N_pos ht (Attempt.moderate f.slice.fitted)
  refine le_trans (Chance.incl _ ?_) (hu.trans (le_trans ?_ f.slice.shape.little))
  · intro z hz
    unfold shelteredEnd at hz
    push Not at hz
    obtain ⟨t,h₁,h₂,h₃⟩ := hz
    exact ⟨t,by omega,by omega,h₃.le⟩
  exact mul_le_mul_of_nonneg_right (le_self_pow₀ f.slice.shape.width
    (by decide : (2:ℕ) ≠ 0)) f.slice.shape.fade

end Last

theorem deterministic_shift {m p : ℕ} {A : Plan m p} {g : A.Admissible}
    {Ω : Type} {ν : Chance Ω} {U : Ω → ℕ → Row m p b.N}
    (hx : Law g b ν T U) (ht : s+t ≤ T) :
    Law g b ν t (fun z => Chance.shift s (U z)) := by
  intro i hi f hf
  simp only [Chance.shift,← add_assoc]
  exact hx _ (by omega) f (fun z u he => hf _ _ fun j hj => he (s+j) (by omega))

theorem Pilot.last_small (h : P.Pilot η r) (a : ℕ) (N : ℕ) (ρ : ℝ) :
    ∀ᶠ b in conv, Last h a b N ρ → ∀ x, (reel h.scene.legal b.N (h.endTime a b)).pr
      (fun z => ¬Small (P.B.table.make P.ε P.θ) b (Relay.extent P.n P.δ) (P.rawError N)
        (Chance.shift (a+h.duration b-Relay.extent P.n P.δ)
          (Empirical.actual (P.B.table.make P.ε P.θ) b x z))) ≤ Short.unit b.N^2 := by
  by_cases he : 0 < P.rawError N
  · filter_upwards [(budgets.grow _).eventually (short_tail (2*P.n) (memory P.n) (last₀) he)]
      with b hh hf x
    have ht := hf.add.le.trans (Nat.le_add_right _ (raw P.n P.δ P.ε b.N))
    exact ((deterministic_shift (initial h.scene.legal x) ht).small he.le).trans hh
  exact .of_forall (fun _ hf => (he hf.mild.pos).elim)

end Plant
end Calendar
end Competing
