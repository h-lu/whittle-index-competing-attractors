module
public import Solutions.Entry.Stay

/-! Reconstruct the final guard at any interior period boundary. Absence of a detection is still imposed through the full cutoff, and the ambient law is unchanged. -/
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

def shelteredAt {n : ℕ} (A : Plan (2*n) (memory n)) (δ e : ℝ)
    (u : ℕ) (z : Film (2*n) (memory n) N) :=
  ∀ t, u - raw n δ e N ≤ t → t < u → |Background.Z A z t| ≤ δ/100

local notation "endOK" => shelteredAt (n := P.n) (Q) (P.δ:ℝ) (P.ε:ℝ) u z

structure Interior {P : Plant S} {η r : ℝ} (h : P.Pilot η r)
    (a : ℕ) (b : Budget) (u : ℕ) : Prop extends
    Last h a b b.N (Signal.amplify h.ready.built * P.tol b.N) where
  enough : a + raw P.n P.δ P.ε b.N ≤ u
  before : u ≤ a+h.duration b
  aligned : u ≡ 0 [MOD period P.n]

namespace Interior
variable (f : Interior h a b u)
include f

theorem pad_le : a ≤ pad := by have := f.enough;omega

theorem add : time₀ + last₀ = u := by have := f.far;have := f.guard;have := f.enough;omega

theorem buffer : pad + G ≤ time₀ := by
  have := f.far;have := f.guard;have := f.enough;omega

theorem phase : time₀ ≡ 0 [MOD ℓ] := by
  apply (Relay.extent_phase P.n P.δ).add_right_cancel
  rw [f.add];exact f.aligned

theorem back : a ≤ time₀ := f.pad_le.trans ((Nat.le_add_right ..).trans f.buffer)

theorem film : u < T₀ := f.before.trans_lt f.toLast.end_lt

theorem bad : (μ).pr (fun z => ¬shelteredAt (n := P.n) Q (P.δ:ℝ) (P.ε:ℝ) u z) ≤ x₀^2 := by
  have hs : 0 < a := (by have := span_pos P.n;unfold warm;omega : 0 < warm P.n).trans_le f.slice.start
  have hw := f.enough
  have hle := f.before
  have ht : pad-1+W ≤ T₀ := by rw [Pilot.endTime];omega
  have hu := Noise.outside h.scene.legal b.N_pos ht (Attempt.moderate f.slice.fitted)
  refine le_trans (Chance.incl _ ?_) (hu.trans (le_trans ?_ f.slice.shape.little))
  · intro z hz
    unfold shelteredAt at hz
    push Not at hz
    obtain ⟨t,h₁,h₂,h₃⟩ := hz
    exact ⟨t,by omega,by omega,h₃.le⟩
  exact mul_le_mul_of_nonneg_right (le_self_pow₀ f.slice.shape.width
    (by decide : (2:ℕ) ≠ 0)) f.slice.shape.fade

theorem empty (hc : clear₀) (hx : run₀) (he : ¬ (hit₀) z) (hw : endOK)
    (hl : time₀ ≤ t) (ht : t < u) : (V₀) t = 0 := by
  have hh := f.buffer.trans hl
  refine hc.valid.return_zero hx f.slice.start hc.resets f.pad_le ?_
    (fun u hu hy _ => hw _ hu (hy.trans_lt ht)) hh (ht.trans_le f.film.le)
  rintro ⟨d,hd,u,hl,hu,hv⟩
  exact he ⟨d,hd,u,hl,hu.trans_le (hh.trans (ht.le.trans f.before)),hv⟩

theorem frozen (hc : clear₀) (hx : prime₁) (he : ¬ (other₁) z) (hw : endOK)
    (hl : time₀ ≤ t) (ht : t < u) (hr : R₁ t) : (V₀) t = 0 := by
  have hh := f.buffer.trans hl
  apply hc.run.at_zero hx.late.late hx.set (f.back.trans hl) (ht.le.trans f.film.le) hr
  refine hc.run.return_endpoint f.slice.start hx.opposite f.pad_le hc.resets ?_
    (fun u hu hy _ => hw _ hu (hy.trans_lt ht)) hh (ht.trans_le f.film.le) hr
  rintro ⟨u,hl,hu,hv⟩
  exact he ⟨_,mem_singleton_self _,u,hl,hu.trans_le (hh.trans (ht.le.trans f.before)),hv⟩

theorem primary (hc : clear₀) (hx : prime₁) (he : ¬ (other₁) z) (hw : endOK)
    (hl : time₀ ≤ t) (ht : t < u) (hr : R₀ t) : 3/5 ≤ (V₀) t := by
  have hh := f.buffer.trans hl
  have hv := hc.holds 0 (length_pos _)
  have hn : ¬except := fun ha => he ⟨_,mem_singleton_self _,ha⟩
  have hp := hc.valid.prior hx f.toLast.end_lt.le hv hn
  refine le_trans (by norm_num : (3:ℝ)/5 ≤ 99/100) (hc.valid.close_full
    (hx.late.early.trans (f.back.trans hl)) (ht.le.trans f.film.le) ?_)
  refine hc.valid.full_return hx f.slice.start hc.resets f.pad_le ?_
    (fun u hu hy _ => hw _ hu (hy.trans_lt ht)) hh (ht.trans_le f.film.le) hr ?_ ?_
  · rintro ⟨u,hl,hu,hv'⟩
    exact hv ⟨_,hl,hu.trans_le (hh.trans (ht.le.trans f.before)),hv'⟩
  · exact fun j hj hu hr => (by norm_num : (1:ℝ)/5 ≤ 34/100).trans ((hp j hj (hu.trans (ht.trans_le f.before))).1 hr)
  exact fun j hj hu hr => ((hp j hj (hu.trans (ht.trans_le f.before))).2 hr).trans (by norm_num)
theorem single (hc : clear₀) (hx : prime₁) (he : ¬ (other₁) z) (hw : endOK)
    (ht : t ≤ σ₀) (hv : 0 < (V₀) ((time₀)+t)) : t ≡ 0 [MOD ℓ] := by
  have hl := Last.length (P := P)
  have hu : (time₀)+t < u := by have := f.add;omega
  have h₁ := f.primary hc hx he hw le_rfl (by omega) f.phase
  have ha : α₀ + Calendar.after P.n (Calendar.count P.n) j₀ ≤ time₀ := by
    have ht' : Logic.Table.readyAt P.n j₀ α₀ + 4*σ₀ ≤ a := hx.late
    unfold Logic.Table.readyAt at ht'
    exact le_trans (by omega : α₀ + Calendar.after P.n (Calendar.count P.n) j₀ ≤ a) f.back
  have hh : t ≡ 0 [MOD J₁] := by
    by_contra hn
    exact hv.ne ((hc.run.track (x := x)).silence hc.run.stable hc.run.fit.built.safe hc.run.narrow
      (ha.trans (Nat.le_add_right ..)) (hu.le.trans f.film.le)
      (le_trans (Nat.le_add_right ..) (hu.le.trans f.film.le))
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
  have hu : (time₀)+t+J₁ ≤ u := by have := f.add;omega
  have hh : (time₀)+t ≡ 0 [MOD ℓ] := by simpa using f.phase.add hr
  have hf := hc.valid.locked hx f.toLast.end_lt.le (hc.holds 0 (length_pos _)) hn
    (f.back.trans ((Nat.le_add_right ..).trans (Nat.le_add_right ..))) (hu.trans f.before) hh
  simpa only [Logic.Table.Steady,Relay.atTime,add_assoc] using hf

end Interior

end Plant
end Calendar
end Competing
