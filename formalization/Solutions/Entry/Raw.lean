module
public import Solutions.Entry.Markers

/-! Strict margins for all steady-state locks, and the empty half of the cycle. -/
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

open Logic Logic.Gate Logic.Table
variable {f : ℕ → ℝ} {v : Fin P.n}
local notation "radius₀" => |f t - (target₁) t| ≤ θ₀
local notation "height₀" => Board.raw P.B v (f t)
local notation "direct₁" => t ≡ slot v.succ [MOD ℓ]


theorem high_pre {U : Logic.Table I} {g : Gate I} (h : U.Gains) (r : ℝ)
    (hg : highGuard g) : 2 ≤ U.circuit.pre lit r g := by
  have hi : g ≠ Gate.input := by rcases hg with rfl|rfl|rfl <;> simp
  have ht : g ≠ tape := by rcases hg with rfl|rfl|rfl <;> simp
  rw [h.setting.other hi ht,U.score_eq hi]
  have := h.lock
  rcases hg with rfl|rfl|rfl <;> norm_num [eqn,target,lit,sgn,Logic.sign,Logic.delta]
  linarith

theorem low_pre {U : Logic.Table I} {g : Gate I} (h : U.Gains) (r : ℝ)
    (hg : lowGuard g) : U.circuit.pre lit r g ≤ -2 := by
  have hi : g ≠ Gate.input := by rcases hg with rfl|rfl|rfl|rfl <;> simp
  have ht : g ≠ tape := by rcases hg with rfl|rfl|rfl|rfl <;> simp
  rw [h.setting.other hi ht,U.score_eq hi]
  have := h.lock
  rcases hg with rfl|rfl|rfl|rfl <;> norm_num [eqn,target,lit,sgn,Logic.sign,Logic.delta]
  linarith

theorem Ready.raw_close (hp : P.Ready) (hb : b.alpha ∈ P.model.J.closed)
    (he : direct₁) (hr : radius₀) :
    |height₀ - P.C.pre lit (β₀/P.w) (P.C.group v)| ≤ 1/4 := by
  have ht : P.B.raw v ((target₁) t) = P.C.pre lit (β₀/P.w) (P.C.group v) :=
    ((hp.pattern hb).direct he).trans (S.program.gains.setting.drive v)
  rw [← ht,Board.raw,Board.raw,← sub_div,sub_sub_sub_cancel_right,abs_div,
    abs_of_pos hp.built.valid.lam,div_le_iff₀ hp.built.valid.lam]
  change _ ≤ 1/4*(P.w:ℝ)
  linarith only [hr,hp.small,hp.tuned.room.real]

theorem off_slot {n t : ℕ} {i : Fin n}
    (hh : t ≡ half n + slot i.succ [MOD period n]) :
    ¬t ≡ 0 [MOD period n] ∧ ∀ j : Fin n, ¬t ≡ slot j.succ [MOD period n] := by
  have ha := slot_lt i.succ
  have hb : half n + slot i.succ < period n := by unfold period;omega
  constructor
  · intro he
    have hu := (hh.symm.trans he).eq_of_lt_of_lt hb (length_pos _)
    omega
  intro j he
  have hu := (hh.symm.trans he).eq_of_lt_of_lt hb (period_lt _)
  have := slot_lt j.succ;omega

theorem Ready.cold (hp : P.Ready) (hs : s+J₁ ≤ a)
    (hl : ∀ t, s ≤ t → t < a → f t ≤ 8) : P.U.Cold P.w P.δ f s := by
  intro i _
  have hi : slot i.succ < J₁ := slot_lt _
  have hh := hl (s+slot i.succ) (Nat.le_add_right ..) (by omega)
  change P.B.raw i _ ≤ _
  rw [Board.raw,div_le_iff₀ hp.built.valid.lam]
  change _ ≤ -1/4*(P.w:ℝ)
  linarith only [hh,hp.tuned.height i,hp.tuned.tiny]

theorem Ready.steady (hp : P.Ready) (hb : b.alpha ∈ P.model.J.closed)
    (hs : s+J₁ ≤ a) (ht : R₀ s) (hl : ∀ t, t < a → |f t - (target₁) t| ≤ θ₀) :
    P.U.Steady P.w P.δ f s := by
  have hh (i : Fin P.n) := abs_le.mp (hp.raw_close (v := i) hb (t := s+slot i.succ)
    (by simpa using (show s ≡ 0 [MOD ℓ] from ht).add_right (slot i.succ))
    (hl _ (Nat.add_lt_add_left (slot_lt _) s |>.trans_le hs)))
  constructor
  · intro i hi
    change 5/4 ≤ P.B.raw i _
    exact le_trans (by norm_num : (5:ℝ)/4 ≤ 2-1/4)
      (by linarith only [(hh i).1,high_pre S.program.gains (β₀/P.w) hi])
  intro i hi
  change P.B.raw i _ ≤ _
  linarith only [(hh i).2,low_pre S.program.gains (β₀/P.w) hi]

theorem Ready.blank (hp : P.Ready) (hb : b.alpha ∈ P.model.J.closed)
    (hs : s+J₁ ≤ a) (ht : R₁ s) (hl : ∀ t, t < a → |f t - (target₁) t| ≤ θ₀) :
    P.U.Cold P.w P.δ f s := by
  intro i _
  have hi : slot i.succ < J₁ := slot_lt _
  have ht' := off_slot (i := i) (ht.add_right (slot i.succ))
  have hh := ((hp.pattern hb).elsewhere ht'.1 ht'.2).2
  change (target₁) (s+slot i.succ) < 7 at hh
  have hv := (abs_le.mp (hl _ ((Nat.add_lt_add_left hi s).trans_le hs))).2
  change P.B.raw i _ ≤ _
  rw [Board.raw,div_le_iff₀ hp.built.valid.lam]
  change _ ≤ -1/4*(P.w:ℝ)
  linarith only [hv,hh,hp.tuned.height i,hp.tuned.tiny,hp.small]

end Plant
end Calendar
end Competing
