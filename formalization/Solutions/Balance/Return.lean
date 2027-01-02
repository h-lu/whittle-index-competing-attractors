module
public import Solutions.Balance.Interior

/-! At each aligned interior date use the population-dependent innovation threshold. Use its marginal tail probability separately for each such date. -/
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
local notation "time₀" => u - (last₀)
local notation "pad" => u - W
local notation "B₀" => P.rawError b.N
local notation "ξ₀" => P.tol b.N
local notation "end₀" => Chance.shift (time₀) (X)
local notation "trail" => Relay.atTime (Y) (time₀)
local notation "quiet₁" => Small Q b (last₀) B₀ (end₀)
local notation "other₁" => Attempt.any Q (singleton J₁) a (s₀) b.K
local notation "except" => Noise.alarm Q R₁ a (s₀) false b.K z
local notation "record" => fun t => Empirical.point b ((end₀) t)
local notation "error₀" => Innovation.error Q b (end₀)

local notation "endOK" => shelteredAt (n := P.n) (Q) (P.δ:ℝ) (P.ε:ℝ) u z
local notation "rise₀" => Noise.alarm Q R₀ a (s₀) true b.K z
local notation "height₁" => 34/100 ≤ (V₀) t
local notation "last₁" => Relay.Course P.U P.w P.δ β₀ (trail) (last₀)
local notation "solo₁" => Relay.Single P.n (trail) (last₀)
local notation "watch" => Relay.Physical P.U P.w P.δ P.ε P.θ b.alpha (trail) (record) (error₀)

local notation "smallEnd" => fun w => Small Q b (last₀) B₀
  (Chance.shift (time₀) (Empirical.actual Q b x w))
local notation "badEnd" => fun w => ¬ (smallEnd) w
local notation "stay" => fun w => P.near b ρ d (Empirical.actual Q b x w (s₀))
local notation "stopPrice" => P.penalty + 2

local notation "amp₀" => Signal.amplify h.ready.built
local notation "work₀" => amp₀ * P.tol b.N
local notation "limit₀" => P.duration b.N
local notation "hit₂" => Attempt.any Q (checks P.n d) a (s₀) b.K
local notation "τ₂" => Innovation.date Q (checks P.n d) a (s₀) b.K


namespace Interior
variable (f : Interior h a b u)
include f

omit f in
theorem physical (h : P.Pilot η r) (u : ℕ) (b : Budget)
    (x : Row (2*P.n) (memory P.n) b.N) (z : Film (2*P.n) (memory P.n) b.N) :
    Relay.Physical P.U P.w P.δ P.ε P.θ b.alpha
      (Relay.atTime (Empirical.y Q b x z) (u-last₀))
      (fun i => Empirical.point b ((Chance.shift (u-last₀)
        (Empirical.actual Q b x z)) i))
      (Innovation.error Q b (Chance.shift (u-last₀) (Empirical.actual Q b x z))) := by
  rw [← shift_input];exact h.ready.path _

theorem course (hc : clear₀) (ha : Empirical.prepared P.n j₀ a) (hy : quiet₁)
    (hi : ∀ t, t ≤ σ₀ → 0 < (V₀) ((time₀)+t) → t ≡ 0 [MOD ℓ]) :
    last₁ ∧ solo₁ := by
  have hz := physical h u b x z
  have hm := f.mild.ordinary hz hy
  have hl : Logic.Table.readyAt P.n j₀ α₀ ≤ time₀ := (Nat.le_add_right ..).trans (ha.trans f.back)
  have hu := f.add.le.trans f.film.le
  have hh := hc.valid.frame (x := x)
  exact ⟨Relay.Origin.course hh hl hu hm h.ready.small (fun t ht _ hv => shrink (hi t ht hv)),
    Relay.Origin.propagate hh hl hu hm (dvd_refl _) (fun t ht _ => hi t ht)⟩

theorem conclude (hh : ‖(record) (Relay.extent P.U.circuit.n P.δ) -
    Relay.goal P.U P.w P.δ P.ε P.θ b.alpha d‖ ≤ Signal.amplify h.ready.built * ξ₀) :
    P.near b (work₀) d ((X) (u)) := by
  have ht : (time₀)+Relay.extent P.U.circuit.n P.δ = u := f.add
  exact shift_back ht hh f.accurate

theorem quiet (hc : clear₀) (hx : run₀) (he : ¬ (hit₀) z) (hw : endOK) (hy : quiet₁) :
    P.near b (work₀) false ((X) (u)) := by
  have hp (t) (ht : t < last₀) := f.empty hc hx he hw (Nat.le_add_right _ t)
    (show (time₀)+t < u by have := f.add;omega)
  have hv := f.course hc hx.late hy
    (fun t ht hh => (hh.ne' (hp _ (ht.trans_lt Last.length))).elim)
  exact f.conclude ((physical h u b x z).empty hv.1
    (fun _ hu => (hy _ hu).trans f.mild.bound) hp)

theorem held (hc : clear₀) (hx : prime₁) (he : ¬ (other₁) z) (hw : endOK) (hy : quiet₁) :
    Relay.Held P.U P.w P.δ β₀ (trail) (last₀) (Relay.startBy P.δ+5999) ξ₀ := by
  have hv := f.course hc hx.late hy (fun _ ht => f.single hc hx he hw ht)
  refine f.mild.held (physical h u b x z) hv.1 hv.2 hy ?_ (fun _ ht => f.lock hc hx he ht)
  intro t ht hi
  change t < last₀ at ht
  exact f.primary hc hx he hw (Nat.le_add_right _ t) (by have := f.add;omega)
    (by simpa only [Colony.residue,zero_add] using! f.phase.add hi)

theorem occupied (hc : clear₀) (hx : prime₁) (he : ¬ (other₁) z) (hw : endOK) (hy : quiet₁) :
    P.near b (work₀) true ((X) (u)) := by
  exact f.conclude ((f.held hc hx he hw hy).arrive (physical h u b x z)
    (h.ready.cycle f.scheduled.quota) (fun _ hu => (hy _ hu).trans f.mild.bound))

theorem shield (hx : P.near b ρ d x) (hs : Started h a b ρ)
    (hy : (μ).pr (badEnd) ≤ P.discarded b.N) :
    (μ).pr (fun z => ¬P.near b (work₀) d (Empirical.actual Q b x z u)) ≤
    (μ).pr (hit₂) + ((stopPrice)*x₀^2 + P.discarded b.N) := by
  let init := fun z => if d then
      Empirical.FromOne P.U P.w P.δ P.ε P.θ b x z a 0 J₁ else
      Empirical.FromZero P.U P.w P.δ P.ε P.θ b x z a
  have hi : (μ).pr (fun z => ¬init z) ≤ x₀^2 := by
    cases d
    · exact hs.zero _ hx
    exact hs.one _ hx
  have hv := h.few_bad f.slice f.scheduled.quota
  have hw := (Chance.either (μ) _ _).trans (add_le_add f.bad hy)
  have hz := (Chance.either (μ) _ _).trans (add_le_add hi hw)
  have he := (Chance.either (μ) _ _).trans (add_le_add hv hz)
  refine le_trans (Chance.cover _ ?_) (add_le_add le_rfl (he.trans ?_))
  · intro z hz
    by_contra! hn
    apply hz
    cases d
    · exact f.quiet hn.2.1 hn.2.2.1 hn.1 hn.2.2.2.1 hn.2.2.2.2
    exact f.occupied hn.2.1 hn.2.2.1 hn.1 hn.2.2.2.1 hn.2.2.2.2
  unfold penalty;linarith only [sq_nonneg x₀]

end Interior

end Plant
end Calendar
end Competing
