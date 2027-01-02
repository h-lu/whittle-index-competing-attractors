module
public import Solutions.Entry.Track

/-! The locked and quiet nominal readings and the controller service condition at the primary dates. -/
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


theorem field_eq (P : Plant S) (q : ℝ) : P.field q =
    orbit P.C.layout P.w P.δ P.ε P.θ q (P.C.state Logic.Table.lit P.w (P.A.β q)) := rfl

theorem base_true (P : Plant S) (q : ℝ) : P.base q true = P.field q 0 := by
  rw [base,Relay.goal,ite_eq_left rfl,field_eq]

theorem base_false (P : Plant S) (q : ℝ) : P.base q false = P.A.π := by
  rw [base,Relay.goal,ite_eq_right Bool.false_ne_true]

theorem Ready.pattern (hp : P.Ready) (hb : b.alpha ∈ P.model.J.closed) :
    Pattern P.C.layout P.w P.δ β₀ (P.C.state Logic.Table.lit P.w β₀) :=
  S.program.gains.setting.pattern hp.tuned.room (hp.beta hb)

theorem Ready.cycle (hp : P.Ready) (hb : b.alpha ∈ P.model.J.closed) :
    Cycle P.C.layout P.w P.δ P.ε P.θ b.alpha (P.C.state Logic.Table.lit P.w β₀) :=
  ⟨hp.built,hp.pattern hb⟩

theorem Ready.reference (hp : P.Ready) (hb : b.alpha ∈ P.model.J.closed) :
    Signal.Path P.B P.ε P.θ b.alpha (field₁) 0 := by
  rw [field_eq];exact Signal.periodic_path (hp.cycle hb)

theorem Ready.locked_read (hp : P.Ready) (hb : b.alpha ∈ P.model.J.closed) (t : ℕ) :
    P.A.y b.alpha ((field₁) t) = (target₁) t := by
  rw [field_eq];exact (hp.cycle hb).measured t

theorem Ready.opposite (hp : P.Ready) (hb : b.alpha ∈ P.model.J.closed) (he : R₁ t) :
    (target₁) t = target₀ := by
  let y := P.C.state Logic.Table.lit P.w β₀
  have hh : ∑ i, (P.B.W i (0,true):ℝ) * y i = 0 := by
    have hu (i) : P.B.W i (0,true) = 0 := (hp.pattern hb).opp i
    simp [hu]
  change P.B.wave β₀ y t = _
  rw [hp.built.valid.opposite_wave _ he,hh,mul_zero,add_zero]
  rfl

theorem Ready.width (hp : P.Ready) (ht : 0 < t) (he : ‖Z t‖ ≤ ε) :
    |cap (Q) ((X) t)-1| ≤ 2*(ε/P.ε) := by
  have hw := (Signal.empirical hp.built b (X)).widths_close ht (Signal.Ball.zero he)
  have hc := hw (c1 _)
  have hd := hw (c2 _)
  simp only [Function.comp_apply,Board.w,Board.width₁,Board.width₂] at hc hd
  rw [← Empirical.capacity,show (Q).device = P.B.apparatus P.ε P.θ from rfl,Hardware.capacity]
  norm_num at hc hd
  exact abs_le.mpr (by constructor <;> linarith only [abs_le.mp hc,abs_le.mp hd])

theorem full_service {m p N K : ℕ} {A : Plan m p} {x : Row m p N} (hn : 0 < N)
    (hh : A.Admissible) (hy : cap A x ≤ -Background.signal A K x) :
    ∀ i, lane (x i) → take K x i = true := by
  rw [cap,Background.signal,← neg_div,div_le_div_iff_of_pos_right (mass_pos hh hn)] at hy
  have he : (high x).card + (cohort x).card ≤ K := by
    have hl : ((high x).card:ℝ) + (cohort x).card ≤ K := by linarith only [hy]
    exact_mod_cast hl
  intro i hi
  rw [take,decide_eq_true_iff,first_place _ hi]
  exact (Nat.add_lt_add_left (before_lt ((cohort_iff ..).mpr hi) (label x)) _).trans_le he

end Plant
end Calendar
end Competing
