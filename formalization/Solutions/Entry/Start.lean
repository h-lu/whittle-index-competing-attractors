module
public import Solutions.Entry.Raw

/-! Burn a fixed integral number of cycles. Detecting a marker never relies on clipped activation alone to certify service of the last labelled controller. -/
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

open Background
local notation "frozen₀" => fun _ : ℕ => P.A.π
local notation "field₁" => P.field b.alpha
local notation "target₀" => (P.δ:ℝ)-β₀
local notation "target₁" => P.C.schedule Logic.Table.lit P.w P.δ β₀
local notation "θ₀" => (P.δ:ℝ)/4
local notation "R₀" => Colony.residue P.n 0
local notation "J₁" => half P.n
local notation "R₁" => Colony.residue P.n (half P.n)
local notation "size₁" => Signal.fee (Memory.readTest (m := 2*P.n) (p := memory P.n))
local notation "Z" => Innovation.error Q b (X)
local notation "pt" => fun t => Empirical.point b (X t)

local notation "valid₀" => Empirical.prepared P.n j₀ a
local notation "prime₁" => Empirical.FromOne P.U P.w P.δ P.ε P.θ b x z a 0 J₁
local notation "good₀" => Innovation.Small Q b a ε (X)


theorem choose_start (P : Plant S) : ∃ a, Empirical.prepared P.n (rounds P.w) a ∧
    warm P.n ≤ a ∧ a ≡ 0 [MOD period P.n] := by
  let t := Logic.Table.readyAt P.n (rounds P.w) (Empirical.start P.n) + 4*span P.n
  have ht : t ≤ t*period P.n := Nat.le_mul_of_pos_right _ (length_pos _)
  refine ⟨_,ht,le_trans ?_ ht,by simp [Nat.ModEq]⟩
  unfold t warm;omega

theorem Ready.history_zero (hp : P.Ready) (hb : b.alpha ∈ P.model.J.closed)
    (ha : valid₀) (hv : ∀ t, t < a → |(Y) t - (target₀)| ≤ θ₀) : run₀ := by
  have hh := hp.beta hb
  have hd := hp.tuned.room.lower
  have hu : (P.δ:ℝ) < 1/10000 := hp.built.valid.delta.2
  refine ⟨ha,fun t _ ht => read_zero ?_,fun s _ hs => hp.cold hs ?_⟩
  · linarith only [hd,hh.2,(abs_le.mp (hv t ht)).1]
  intro i _ hi
  linarith only [hu,hh.1,(abs_le.mp (hv i hi)).2]

theorem Ready.history_one (hp : P.Ready) (hb : b.alpha ∈ P.model.J.closed)
    (ha : valid₀) (hv : ∀ t, t < a → |(Y) t - (target₁) t| ≤ θ₀) (hz : good₀) (he : ε/P.ε ≤ θ₀) : prime₁ := by
  have hp' := half_pos P.n
  have hd := hp.tuned.room.lower
  have hh := hp.beta hb
  have hl (i : ℕ) (ht : i < a) (hi : R₀ i) : 1+2*(ε/P.ε) ≤ -(Y) i ∧ 1 ≤ -(Y) i := by
    have hm : (target₁) i = -1-(P.δ:ℝ)-β₀ := (hp.pattern hb).marker hi
    constructor <;> linarith only [(abs_le.mp (hv i ht)).2,hm,he,hh.1,hd]
  refine ⟨ha,length_pos _,by change J₁ < ℓ;unfold period;omega,by rw [zero_add],?_,?_,?_,?_⟩
  · intro t _ ht hi
    have hu := (abs_le.mp (hv t ht)).1
    rw [hp.opposite hb hi] at hu
    exact read_zero (by linarith only [hd,hu,hh.2])
  · intro t _ ht hi
    change _ ≤ read (-(Y) t)
    rw [read_one (hl _ ht hi).2]
    norm_num
  · intro t hs ht hi
    have ht' : 0 < t := by
      have h' : 4*σ₀ ≤ a := (Nat.le_add_left ..).trans ha
      have h'' := twice P.n
      have := span_pos P.n
      change a ≤ t+blockLen P.n at hs
      omega
    apply full_service b.N_pos (hp.built.valid.fits.admissible hp.built.slow hp.built.trim)
    have hu := (abs_le.mp (hp.width (x := x) (z := z) ht' (hz t ht.le))).2
    change cap (Q) ((X) t) ≤ -(Y) t
    linarith only [hu,(hl t ht hi).1]
  exact fun s _ hs => ⟨fun hi => hp.steady hb hs hi hv,fun hi => hp.blank hb hs hi hv⟩

def near (P : Plant S) (b : Budget) (ρ : ℝ) (d : Bool)
    (x : Row (2*P.n) (memory P.n) b.N) := ‖Empirical.point b x-P.base b.alpha d‖ ≤ ρ

structure Started {P : Plant S} {η r : ℝ} (h : P.Pilot η r) (a : ℕ) (b : Budget) (ρ : ℝ) : Prop where
  zero : ∀ x, P.near b ρ false x →
    (reel h.scene.legal b.N (h.endTime a b)).pr (fun z =>
      ¬Empirical.FromZero P.U P.w P.δ P.ε P.θ b x z a) ≤ (Short.unit b.N)^2
  one : ∀ x, P.near b ρ true x →
    (reel h.scene.legal b.N (h.endTime a b)).pr (fun z =>
      ¬Empirical.FromOne P.U P.w P.δ P.ε P.θ b x z a 0 (half P.n)) ≤ (Short.unit b.N)^2

theorem Pilot.start (h : P.Pilot η r) (ha : valid₀) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ b in conv, Started h a b ρ := by
  have hp := h.ready
  obtain ⟨e,he,hd,hh⟩ := hp.closeness a (by have := hp.tuned.room.lower;positivity : 0 < θ₀)
  refine ⟨e,he,?_⟩
  filter_upwards [budgets.quota _,h.initial_small a he] with b hb hv
  constructor
  · intro x hx
    refine le_trans (Chance.incl _ ?_) (hv x)
    intro z hn hz
    rw [near,base_false] at hx
    have hm := hh b x z (fun _ => P.A.π) hx hz (Signal.neutral hp.built (hp.pattern hb).within)
    apply hn
    refine hp.history_zero hb ha (fun t ht => ?_)
    have hh' := hm t ht.le
    rw [Signal.center_value hp.built] at hh'
    exact hh'
  intro x hx
  refine le_trans (Chance.incl _ ?_) (hv x)
  intro z hn hz
  rw [near,base_true] at hx
  have hm := hh b x z (P.field b.alpha) hx hz (hp.reference hb)
  apply hn
  refine hp.history_one hb ha (fun t ht => ?_) hz hd
  rw [← hp.locked_read hb]
  exact hm _ ht.le

end Plant
end Calendar
end Competing
