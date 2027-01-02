module
public import Solutions.Find.Pulse

/-! Choose the radius first, perform the pulse test, then restrict
the offset by tests on one dyadic integer. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset
open scoped Classical
namespace Competing
open Memory
namespace Calendar
variable {n t : ℕ} {P : Layout n} {w κ δ ε : ℚ} {β q : ℝ}

open Filter Topology

def sizeBall (n : ℕ) (ε δ : ℚ) := ε * δ / (8 * expansion n)
def Inside (n : ℕ) (w δ ε e : ℚ) (j : ℕ) :=
  distance w ε j < 1/2 ∧ w/2^j < δ/20 ∧
  4 * (expansion n:ℚ) * distance w ε j ≤ ε*δ ∧
  2 * (expansion n:ℚ) * distance w ε j ≤ e

theorem Inside.exists_large {e : ℚ} (hw : 0 < w) (he : 0 < ε) (hd : 0 < δ) (hp : 0 < e)
    (n : ℕ) : ∀ᶠ j in atTop, Inside n w δ ε e j := by
  have hs : 0 < (ε:ℝ)*δ := by exact_mod_cast mul_pos he hd
  have ht : 0 < (e:ℝ) := Rat.cast_pos.mpr hp
  have hh (c : ℝ) : Tendsto (fun j => c*(distance w ε j:ℝ)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (distance_zero w ε).const_mul c
  filter_upwards [(distance_zero w ε).eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2)),
    small_band hw he hd,(hh (4*expansion n)).eventually (gt_mem_nhds hs),
    (hh (2*expansion n)).eventually (gt_mem_nhds ht)] with j hl hj h₁ h₂
  exact ⟨by rw [← Rat.cast_lt (K := ℝ)];push_cast;exact hl,hj.2.1,
    by exact_mod_cast (show 4*(expansion n:ℝ)*(distance w ε j:ℝ) < ε*δ from h₁).le,
    by exact_mod_cast (show 2*(expansion n:ℝ)*(distance w ε j:ℝ) < e from h₂).le⟩

theorem sizeBall_pos (n : ℕ) (he : 0 < ε) (hd : 0 < δ) : 0 < sizeBall n ε δ := by
  have hl : 1 ≤ (expansion n:ℚ) := by exact_mod_cast expansion_one n
  unfold sizeBall;positivity

namespace Circuit
variable {X : Type} [Fintype X] {C : Circuit X} {on : X → Bool}
  {θ : Trim C.n} {v : Values C.n} {i : Fin C.n}

namespace Setting
variable {e : ℚ} {c : Values C.n} {j k : ℕ} (h : C.Setting on)
    (hp : C.layout.Room w δ) (hb : (C.layout.board w δ).Built ε θ)
include h hp hb

theorem sized : C.Radius on w δ ε θ (sizeBall C.n ε δ) := by
  have he := hb.slow.pos
  have hd := hp.delta
  have hl : 0 < (expansion C.n:ℚ) := lt_of_lt_of_le zero_lt_one
    (by exact_mod_cast expansion_one C.n)
  refine h.certified_radius hp hb (sizeBall_pos _ he hd) ?_
  rw [sizeBall,← mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith [show 0 < (expansion C.n:ℚ) * ε * δ by positivity]

theorem in_control (hc : realVec c = C.centerPt on w δ ε θ)
    (hk : C.pulseTest on w δ ε θ c (sizeBall C.n ε δ) k e)
    (hj : Inside C.n w δ ε e j) (I S) :
    C.Control on w δ ε θ (setup w ε c (sizeBall C.n ε δ) e j I S) := by
  have he := hb.slow.pos
  have hi := band_nontrivial hp.pos he (h := j) (by simpa using (Rat.cast_lt (K := ℝ)).mpr hj.1)
  have ht := steering hb hc hk
  have hd := Rat.cast_pos (K := ℝ) |>.mpr (distance_pos hp.pos he j)
  have h₀ : (distance w ε j:ℝ) < ε*δ/20 := by
    have h₁ : distance w ε j < ε*δ/20 := by
      rw [distance,mul_div_assoc,mul_div_assoc]
      exact mul_lt_mul_of_pos_left hj.2.1 he
    exact_mod_cast h₁
  have hr (q) (hq : q ∈ (band w ε j).closed) : inBand δ ε q := by
    obtain ⟨hh,hl⟩ := band_inside hp.pos he hq
    exact ⟨hh.le,by linarith [le_abs_self (q-1/2)]⟩
  have h₁ : 4 * (expansion C.n:ℝ) * distance w ε j ≤ (ε:ℝ)*δ := by exact_mod_cast hj.2.2.1
  have h₂ : 2 * (expansion C.n:ℝ) * distance w ε j ≤ e := by exact_mod_cast hj.2.2.2
  have hh (q) (hq : q ∈ (band w ε j).closed) :
      tv (C.trace on w δ ε θ q (pulse C.n)) (realVec c) ≤ (e:ℝ)/2 := by
    rw [hc,centerPt]
    have hu := mul_le_mul_of_nonneg_left (band_inside hp.pos he hq).2.le
      (Nat.cast_nonneg (α := ℝ) (expansion C.n))
    exact (h.trace_distance hp hb (hr q hq) (half_band hp hb) (by linarith) _).trans
      (by linarith)
  have hs : 2*(e:ℝ) < sizeBall C.n ε δ := by exact_mod_cast ht.2.1
  have hv := Rat.cast_pos (K := ℝ) |>.mpr ht.1
  refine ⟨⟨h,hp,hb,h.sized hp hb,rfl,rfl,hi,hr,hc,?_⟩,ht,?_,hh⟩
  · exact fun q hq => (hh q hq).trans (show (e:ℝ)/2 ≤ sizeBall C.n ε δ by linarith)
  exact fun _ hq => (band_inside hp.pos he hq).2.le.trans (show (distance w ε j:ℝ) ≤ e by
    linarith [mul_le_mul_of_nonneg_right (expansion_one C.n) hd.le])

end Setting
end Circuit
end Calendar
end Competing
