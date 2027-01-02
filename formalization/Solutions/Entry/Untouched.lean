module
public import Solutions.Entry.Last

/-! No detected crossing through the cutoff. The reset comparison gives an empty or nearly full primary and excludes spurious activations on the entire final segment before the last instant. -/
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

local notation "endOK" => shelteredEnd h a b z
local notation "rise₀" => Noise.alarm Q R₀ a (s₀) true b.K z
local notation "height₁" => 34/100 ≤ (V₀) t
local notation "last₁" => Relay.Course P.U P.w P.δ β₀ (trail) (last₀)
local notation "solo₁" => Relay.Single P.n (trail) (last₀)
local notation "watch" => Relay.Physical P.U P.w P.δ P.ε P.θ b.alpha (trail) (record) (error₀)


namespace Last
variable (f : Last h a b N ρ)
include f

theorem back : a ≤ time₀ := f.pad_le.trans ((Nat.le_add_right ..).trans f.buffer)

theorem end_lt : s₀ < T₀ :=
  Nat.lt_add_of_pos_right f.slice.room.pos

theorem empty (hc : clear₀) (hx : run₀) (he : ¬ (hit₀) z) (hw : endOK)
    (hl : time₀ ≤ t) (ht : t < s₀) : (V₀) t = 0 := by
  have hh := f.buffer.trans hl
  refine hc.valid.return_zero hx f.slice.start hc.resets f.pad_le ?_
    (fun u hu hy _ => hw _ hu (hy.trans_lt ht)) hh (ht.trans_le f.end_lt.le)
  rintro ⟨d,hd,u,hl,hu,hv⟩
  exact he ⟨d,hd,u,hl,hu.trans_le (hh.trans ht.le),hv⟩

theorem frozen (hc : clear₀) (hx : prime₁) (he : ¬ (other₁) z) (hw : endOK)
    (hl : time₀ ≤ t) (ht : t < s₀) (hr : R₁ t) : (V₀) t = 0 := by
  have hh := f.buffer.trans hl
  apply hc.run.at_zero hx.late.late hx.set (f.back.trans hl) (ht.le.trans f.end_lt.le) hr
  refine hc.run.return_endpoint f.slice.start hx.opposite f.pad_le hc.resets ?_
    (fun u hu hy _ => hw _ hu (hy.trans_lt ht)) hh (ht.trans_le f.end_lt.le) hr
  rintro ⟨u,hl,hu,hv⟩
  exact he ⟨_,mem_singleton_self _,u,hl,hu.trans_le (hh.trans ht.le),hv⟩

theorem primary (hc : clear₀) (hx : prime₁) (he : ¬ (other₁) z) (hw : endOK)
    (hl : time₀ ≤ t) (ht : t < s₀) (hr : R₀ t) : 3/5 ≤ (V₀) t := by
  have hh := f.buffer.trans hl
  have hv := hc.holds 0 (length_pos _)
  have hn : ¬except := fun ha => he ⟨_,mem_singleton_self _,ha⟩
  have hp := hc.valid.prior hx f.end_lt.le hv hn
  refine le_trans (by norm_num : (3:ℝ)/5 ≤ 99/100) (hc.valid.close_full
    (hx.late.early.trans (f.back.trans hl)) (ht.le.trans f.end_lt.le) ?_)
  refine hc.valid.full_return hx f.slice.start hc.resets f.pad_le ?_
    (fun u hu hy _ => hw _ hu (hy.trans_lt ht)) hh (ht.trans_le f.end_lt.le) hr ?_ ?_
  · rintro ⟨u,hl,hu,hv'⟩
    exact hv ⟨_,hl,hu.trans_le (hh.trans ht.le),hv'⟩
  · exact fun j hj hu hr => (by norm_num : (1:ℝ)/5 ≤ 34/100).trans ((hp j hj (hu.trans ht)).1 hr)
  exact fun j hj hu hr => ((hp j hj (hu.trans ht)).2 hr).trans (by norm_num)
theorem single (hc : clear₀) (hx : prime₁) (he : ¬ (other₁) z) (hw : endOK)
    (ht : t ≤ σ₀) (hv : 0 < (V₀) ((time₀)+t)) : t ≡ 0 [MOD ℓ] := by
  have hl := length (P := P)
  have hu : (time₀)+t < s₀ := by have := f.add;omega
  have h₁ := f.primary hc hx he hw le_rfl (by omega) f.phase
  have ha : α₀ + Calendar.after P.n (Calendar.count P.n) j₀ ≤ time₀ := by
    have ht' : Logic.Table.readyAt P.n j₀ α₀ + 4*σ₀ ≤ a := hx.late
    unfold Logic.Table.readyAt at ht'
    exact le_trans (by omega : α₀ + Calendar.after P.n (Calendar.count P.n) j₀ ≤ a) f.back
  have hh : t ≡ 0 [MOD J₁] := by
    by_contra hn
    exact hv.ne ((hc.run.track (x := x)).silence hc.run.stable hc.run.fit.built.safe hc.run.narrow
      (ha.trans (Nat.le_add_right ..)) (hu.le.trans f.end_lt.le)
      (le_trans (Nat.le_add_right ..) (hu.le.trans f.end_lt.le))
      (by omega) (by omega) ((by norm_num : (2:ℝ)/100 ≤ 3/5).trans h₁)
      (fun hh => hn (Nat.ModEq.add_left_cancel' (time₀) (by rw [add_zero];exact hh)))).symm
  obtain ⟨k,hk|hk⟩ := Relay.Course.paired hh
  · rw [hk];exact Relay.mod_period ..
  have hr : (time₀)+t ≡ J₁ [MOD ℓ] := by
    rw [hk,← add_assoc]
    simpa only [zero_add,add_zero] using (f.phase.add_right J₁).add (Relay.mod_period P.n k)
  exact (hv.ne (f.frozen hc hx he hw (Nat.le_add_right ..) hu hr).symm).elim

theorem lock (hc : clear₀) (hx : prime₁) (he : ¬ (other₁) z)
    (ht : t+J₁ ≤ last₀) (hr : R₀ t) : P.U.Steady P.w P.δ (trail) t := by
  have hn : ¬except := fun ha => he ⟨_,mem_singleton_self _,ha⟩
  have hu : (time₀)+t+J₁ ≤ s₀ := by have := f.add;omega
  have hh : (time₀)+t ≡ 0 [MOD ℓ] := by simpa using f.phase.add hr
  have hf := hc.valid.locked hx f.end_lt.le (hc.holds 0 (length_pos _)) hn
    (f.back.trans ((Nat.le_add_right ..).trans (Nat.le_add_right ..))) hu hh
  simpa only [Logic.Table.Steady,Relay.atTime,add_assoc] using hf

end Last

end Plant
end Calendar
end Competing
