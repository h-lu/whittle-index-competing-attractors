module
public import Solutions.Fixed.Combine
public import Solutions.Island.Strict

/-! Choose the new bounds in parameter order. The admissible ticket is still selected by the same terminating rational search. -/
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
open Scale Island
variable {n : ℕ} {κ δ : ℚ}

theorem below_real {x : ℝ} (hx : 0 < x) : ∃ q : ℚ, 0 < q ∧ (q:ℝ) < x := by
  obtain ⟨q,h,h'⟩ := exists_rat_btwn hx
  exact ⟨q,Rat.cast_pos.mp h,h'⟩

theorem thresholds (n : ℕ) (hd : (δ:ℝ) ∈ Set.Ioo (0:ℝ) (1/10000))
    (hk : δ < κ) (hy : 10000*(blockLen n:ℝ)*δ ≤ (κ:ℝ)^2)
    {x : ℝ} (hx : 0 < x) :
    ∃ η r : ℝ, 0 < η ∧ η < x ∧ η ≤ (δ:ℝ)/1000 ∧ ∃ b : ℚ, 0 < b ∧
      ∀ ε : ℚ, 0 < ε → ε < b → Rates n δ κ ε η r := by
  have hu := hd.1
  have hl : 0 < (blockLen n:ℝ) := Nat.cast_pos.mpr (block_pos n)
  have hf : 0 < (κ:ℝ) := hu.trans (Rat.cast_lt.mpr hk)
  obtain ⟨r,hr,hr'⟩ := exists_between (lt_min
    (show 0 < (δ:ℝ)/30 by positivity)
    (show 0 < (δ:ℝ)^2/10000000/(5000*blockLen n) by positivity))
  obtain ⟨η,he,he'⟩ := exists_between (lt_min hx
    (lt_min (show 0 < (δ:ℝ)/1000 by positivity) (show 0 < r/16 by positivity)))
  obtain ⟨hv,hh⟩ := lt_min_iff.mp he'
  obtain ⟨hs,ha⟩ := lt_min_iff.mp hh
  have hc : 0 < Background.rate (memory n) η := by
    unfold Background.rate Chance.rate Background.limit;positivity
  obtain ⟨b,hb,hb'⟩ := below_real (div_pos hc (pow_pos hf 2))
  refine ⟨η,r,he,hv,hs.le,b,hb,fun ε hp ht =>
    ⟨hd,Rat.cast_lt.mpr hk,Rat.cast_pos.mpr hp,he,⟨hr,?_,by linarith⟩,hy,?_,?_⟩⟩
  · linarith [(lt_min_iff.mp hr').1]
  · linarith [(lt_div_iff₀ (by positivity)).mp (lt_min_iff.mp hr').2]
  exact ((lt_div_iff₀' (by positivity)).mp ((Rat.cast_lt.mpr ht).trans hb')).le

theorem tuned_below (L : Layout n) {x : ℚ} (hx : 0 < x)
    (y : ℚ → ℚ) (hy : ∀ w, 0 < w → 0 < y w)
    (z : ℚ → ℚ → ℚ) (hz : ∀ w κ, 0 < w → 0 < κ → 0 < z w κ) :
    ∃ w κ δ : ℚ, Kick.Tuned L w κ δ ∧ w < x ∧ κ < y w ∧ δ < z w κ ∧
      κ ≤ 1 ∧ 10000*(blockLen n:ℝ)*δ ≤ (κ:ℝ)^2 := by
  let w := reduce L.cap (min x (Kick.bound L))
  obtain ⟨hw,hw',hw''⟩ := reduced L.cap_pos (lt_min hx (Kick.bound_pos L))
  let κ := reduce (kmax n w) (min (y w) 1)
  obtain ⟨hk,hk',hk''⟩ := reduced (kmax_pos n hw) (lt_min (hy w hw) zero_lt_one)
  have hb : 0 < (blockLen n:ℝ) := Nat.cast_pos.mpr (block_pos _)
  have hh : 0 < (κ:ℝ) := Rat.cast_pos.mpr hk
  obtain ⟨v,hv,hv'⟩ := below_real (show 0 < (κ:ℝ)^2/(10000*blockLen n) by positivity)
  let δ := reduce (dmax w κ) (min (z w κ) v)
  obtain ⟨hd,hd',hd''⟩ := reduced (dmax_pos hw hk) (lt_min (hz w κ hw hk) hv)
  exact ⟨w,κ,δ,⟨⟨hw,hw',hk,hk',hd,hd'⟩,(lt_min_iff.mp hw'').2⟩,(lt_min_iff.mp hw'').1,
    (lt_min_iff.mp hk'').1,(lt_min_iff.mp hd'').1,(lt_min_iff.mp hk'').2.le,
    ((lt_div_iff₀' (by positivity)).mp ((Rat.cast_lt.mpr (lt_min_iff.mp hd'').2).trans hv')).le⟩

end Calendar
end Competing
