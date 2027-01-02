module
public import Solutions.Coupling.Duel

/-! Once an isolated history has returned to its endpoint, small reservoir fluctuations preserve it. The actual capacity enters both implications. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Function
open scoped Classical
namespace Competing

open Memory Memory.Node Colony
open Background
namespace Empirical
variable {m p N K t u : ℕ} {P : Plan m p}

variable {b : Budget} {η : ℝ}

open Calendar
variable {n a d T : ℕ} {κ : ℝ} {B : Board n} {ε : ℚ} {θ : Trim n}
  {x : Row (2*n) (memory n) b.N}
  {z : Film (2*n) (memory n) b.N}
local notation "A" => B.table.make ε θ
local notation "D" => (B.δ:ℝ)
local notation "β₀" => Hardware.β (B.apparatus ε θ) b.alpha
local notation "X" => actual A b x z
local notation "Vₜ" => v A b x z
local notation "Yₜ" => y A b x z

open Island
variable {init : Bool}
local notation "R" => Colony.residue n d
local notation "Y" => probe A d a init b.K z
local notation "π₀" => policy (m := 2*n) (p := memory n) (N := b.N) R a init b.K

open Calendar.Logic.Table.Frame
variable {s l r j : ℕ}
local notation "J" => rounds B.lam
local notation "L" => period n
local notation "H" => half n
local notation "S" => Calendar.span n

theorem retain {f : Sample} {n d a b s l t : ℕ} {δ β η : ℝ}
    (h : Law n d a b δ β η f) (ha : a ≤ s) (hs : pause n d s l f)
    (hz : ∀ u, s ≤ u → u ≤ t → u ≡ d [MOD period n] → f.z u ≤ 3*δ/4)
    (ht : l ≤ t) (hu : t < b) (hr : t ≡ d [MOD period n]) : f.v t = 0 := by
  obtain ⟨j,hj,hjl,hg⟩ := hs
  have hh := hjl.trans ht
  clear ht
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    refine (h.first (by omega) hu hr ?_ (hz _ (by omega) le_rfl hr)).1
    intro u hv
    have h₁ := hv.lt
    have h₂ := hv.near
    rcases lt_or_ge u j with hl|hl
    · exact hg _ (by omega) hl (hv.same.trans hr)
    exact ih u h₁ (fun _ h₁ h₂ => hz _ h₁ (h₂.trans hv.lt.le)) (by omega) (hv.same.trans hr) hl

variable {g : ℕ}
namespace Run
variable (h : Run B ε θ κ η b T z)
include h

theorem return_endpoint (ha : warm n ≤ a) (hd : d < L) (hs : a ≤ s)
    (hv : Attempt.resets A a T g b.K z)
    (he : ¬Noise.alarm A R a (s+g) init b.K z)
    (hz : ∀ u, s ≤ u → u ≤ t → R u → |Z A z u| ≤ D/100)
    (ht : s+g ≤ t) (hu : t < T) (hr : R t) :
    (Island.sample A d a init b.K z).v t = 0 := by
  apply retain (h.fit.law ha le_rfl h.safe.1 d init) hs (hv d hd init s hs (by omega) he) _ ht hu hr
  intro u hl hu hd
  have hx : |(Island.sample A d a init b.K z).z u| ≤ D/100 := by
    simpa only [Island.sample,orient_abs,abs_neg] using hz u hl hu hd
  linarith [le_abs_self ((Island.sample A d a init b.K z).z u),h.fit.built.valid.delta.1]

theorem cap_pos (ht : start n ≤ t) (hu : t ≤ T) : 0 < cap A (X t) := by
  linarith [(abs_le.mp (h.cap_close (x := x) ht hu)).1,h.fit.small,h.fit.built.valid.delta.2]

theorem at_zero (ha : start n + margin n (Calendar.count n) ≤ a)
    (hi : initialized A b x z a d false) (ht : a ≤ t) (hu : t ≤ T) (hr : R t)
    (hv : (Island.sample A d a false b.K z).v t = 0) : Vₜ t = 0 := by
  by_contra he
  have hp := ((level (P := A) (b := b) (x := x) (z := z) t).1).lt_of_ne (Ne.symm he)
  let y' := probe A d a false b.K z t
  have hh : (high y').card ≤ (high (X t)).card := (h.dominate ha hi ht hu hr).1 hp
  have hc : Common (X t) y' := common (by unfold start at ha;omega)
  have hk : 0 < cap A y' := by
    have hx := h.cap_pos (x := x) (by omega : start n ≤ t) hu
    rwa [cap,hc.labels] at hx
  have hs : 0 < -signal A b.K (X t) := by
    change 0 < clip 1 (-signal A b.K (X t)) at hp
    simpa using hp.trans_le (min_le_right ..)
  have hy : 0 < -signal A b.K y' :=
    hs.trans_le (neg_le_neg (div_le_div_of_nonneg_right
      (sub_le_sub (Nat.cast_le.mpr hh) le_rfl) h.fit.mass.le))
  rw [action h.fit.mass ht hr] at hv
  exact (lt_min hk (hy.trans_le (le_max_left ..))).ne' hv

theorem at_full (ha : start n ≤ a) (ht : a ≤ t) (hu : t ≤ T) (hr : R t)
    (hv : (Island.sample A d a true b.K z).v t = 0)
    (he : (high (X t)).card = (high (probe A d a true b.K z t)).card) :
    cap A (X t) ≤ -Yₜ t := by
  have hc : Common (X t) (probe A d a true b.K z t) := common (by unfold start at ha;omega)
  have hq := h.cap_pos (x := x) (ha.trans ht) hu
  rw [action h.fit.mass ht hr] at hv
  change clip (cap A (probe A d a true b.K z t))
    (cap A (probe A d a true b.K z t) - -signal A b.K (probe A d a true b.K z t)) = 0 at hv
  change cap A (X t) ≤ -signal A b.K (X t)
  unfold cap signal at hv
  rw [← he,← hc.labels] at hv
  by_contra! hl
  exact (lt_min hq ((sub_pos.mpr hl).trans_le (le_max_left ..))).ne' hv

end Run

end Empirical
end Competing
