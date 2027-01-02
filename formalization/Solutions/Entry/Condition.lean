module
public import Solutions.Entry.First

/-! Condition on a crossing in the short interval. The chance of bad preparation or exceptional coupling is divided by the actual detection probability. -/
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


def penalty (P : Plant S) := 4+14*(period P.n:ℝ)
def toll (P : Plant S) := 2 * P.penalty

theorem toll_pos (P : Plant S) : 0 < P.toll := by unfold toll penalty;positivity

namespace Cut
variable (q : Cut h a b) {E L : Film (2*P.n) (memory P.n) b.N → Prop}
include q

theorem losses (hp : 0 < (μ).pr (hit)) (hf : F ⊆ range ℓ) (he : F.Nonempty)
    (hh : (μ).pr (fun z => ¬ E z) ≤ x₀^2)
    (hl : ∀ z, (hit) z → (clean) z → E z → ¬L z) :
    (Chance.given hp).pr L ≤ P.toll/b.N := by
  rw [Chance.given_pr,div_le_iff₀ hp]
  have hu := h.few_bad q.slice q.scheduled.quota
  have hm : (μ).pr (fun z => (hit) z ∧ L z) ≤ (μ).pr (fun z => ¬(clean) z) +
      (μ).pr (fun z => ¬ E z) := by
    refine Chance.cover _ ?_
    rintro z ⟨he',hl'⟩
    exact or_iff_not_imp_left.mpr fun hc he'' => hl z he' (not_not.mp hc) he'' hl'
  have hd := mul_le_mul_of_nonneg_left (q.pos hf he)
    (mul_nonneg P.toll_pos.le (Short.unit_pos b.N_pos).le)
  rw [div_eq_mul_inv]
  change _ ≤ P.toll*x₀ * (μ).pr (hit)
  refine le_trans ?_ hd
  unfold toll penalty
  linarith only [hm,hu,hh]

theorem post (hp : 0 < (μ).pr (hit)) (hf : F ⊆ range ℓ) :
    Law h.scene.legal b (Chance.given hp) t₁ (later) :=
  stopped (date_stop hf) q.time hp

theorem cost (hp : 0 < (μ).pr (hit)) (hf : F ⊆ range ℓ) (he : F.Nonempty)
    (hh : (μ).pr (fun z => ¬ E z) ≤ x₀^2)
    (hl : ∀ z, (hit) z → (clean) z → E z → (quiet₀) ((later) z) → L z) :
    (Chance.given hp).pr (fun z => ¬ L z) ≤ P.toll/b.N + P.discarded b.N := by
  refine le_trans (Chance.cover _ ?_) (add_le_add
    (q.losses (L := fun z => ¬L z ∧ (quiet₀) ((later) z)) hp hf he hh ?_)
    (q.scheduled.small (h := h.toExperiment) (q.post (x := x) hp hf)))
  · intro z hz
    exact or_iff_not_imp_right.mpr fun hm => ⟨hz,not_not.mp hm⟩
  exact fun z hz hc hd hn => hn.1 (hl z hz hc hd hn.2)

theorem zero_pos : 0 < pr₀ :=
  q.positive (Subset.refl _) (nonempty_range_iff.mpr (length_pos P.n).ne')

theorem one_pos (hj : j < ℓ) : 0 < pr₁ :=
  q.positive (singleton_subset_iff.mpr (mem_range.mpr hj)) (singleton_nonempty _)

def trial (q : Cut h a b) (x : Row (2*P.n) (memory P.n) b.N) : Post P b :=
  ⟨Film (2*P.n) (memory P.n) b.N,Chance.given q.zero_pos,
    Innovation.after Q b x (Innovation.date Q (range ℓ) a (s₀) b.K)⟩

theorem valid (hh : (μ).pr (fun z => ¬ (start₀) z) ≤ x₀^2) :
    (q.trial x).Valid h.toExperiment P.toll :=
  ⟨q.post q.zero_pos (Subset.refl _),
    q.cost (x := x) (L := fun z => P.racing b ((X₀) z)) q.zero_pos (Subset.refl _)
      (nonempty_range_iff.mpr (length_pos P.n).ne') hh fun _ he hc hp => q.race hc hp he⟩

theorem descent (hj : j < ℓ) (hh : (μ).pr (fun z => ¬ (start₁) z) ≤ x₀^2)
    (hf : near₀) :
    1-(P.toll/b.N + P.discarded b.N) ≤
      (Chance.given (q.one_pos hj)).pr (fun z => P.landed b ρ false ((X₁) z)) := by
  have hu := q.cost (x := x) (L := fun z => P.landed b ρ false ((X₁) z)) (q.one_pos hj)
    (singleton_subset_iff.mpr (mem_range.mpr hj)) (singleton_nonempty _) hh
    (fun _ he hc hp hs => q.returns hc hp he hs hf)
  rw [Chance.compl] at hu
  linarith only [hu]


end Cut

end Plant
end Calendar
end Competing
