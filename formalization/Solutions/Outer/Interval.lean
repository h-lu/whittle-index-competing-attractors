module
public import Solutions.Kick.Control
public import Solutions.Spectrum.Cells

/-! The quota band is selected after the arm. The exact dyadic
offset at the input produces the frozen affine coordinate. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter Topology
namespace Competing

theorem Construction.bijective {d} (C : Construction d) (h : C.J.nontrivial) :
    Set.BijOn C.ξ C.J.closed (Set.Icc (3/5) (4/5)) := by
  have hl : C.quotaAt (3/5) = C.J.left := by unfold quotaAt;ring
  have hr : C.quotaAt (4/5) = C.J.right := by unfold quotaAt;ring
  have he := C.scale_strict h
  refine ⟨fun q hq => ?_,he.injective.injOn,fun x hx => ⟨C.quotaAt x,?_,C.scale_quota h x⟩⟩
  · exact ⟨(C.scale_quota h _).symm.trans_le (he.monotone (hl.trans_le hq.1)),
      (he.monotone (hq.2.trans_eq hr.symm)).trans_eq (C.scale_quota h _)⟩
  exact ⟨hl.symm.trans_le ((C.quota_strict h).monotone hx.1),
    ((C.quota_strict h).monotone hx.2).trans_eq hr⟩

namespace Calendar
variable {w ε δ : ℚ} {h : ℕ} {q : ℝ}

def distance (w ε : ℚ) (h : ℕ) := ε*w/2^h
def band (w ε : ℚ) (h : ℕ) : Segment :=
  ⟨1/2 + distance w ε h * (3/5),1/2 + distance w ε h * (4/5)⟩

theorem distance_zero (w ε : ℚ) :
    Tendsto (fun h => (distance w ε h:ℝ)) atTop (𝓝 0) := by
  simp only [distance,Rat.cast_div,Rat.cast_mul,Rat.cast_pow,Rat.cast_ofNat]
  exact (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).const_div_atTop _

theorem distance_pos (hw : 0 < w) (he : 0 < ε) (h) : 0 < distance w ε h :=
  div_pos (mul_pos he hw) (by positivity)

theorem band_nontrivial (hw : 0 < w) (he : 0 < ε) (hl : (distance w ε h:ℝ) < 1/2) :
    (band w ε h).nontrivial := by
  have ht : distance w ε h < 1/2 := (Rat.cast_lt (K := ℝ)).mp (by simpa using hl)
  have := distance_pos hw he h
  simp only [Segment.nontrivial,band]
  constructor
  · linarith
  constructor <;> linarith

theorem band_inside (hw : 0 < w) (he : 0 < ε) (hq : q ∈ (band w ε h).closed) :
    1/2 < q ∧ |q-1/2| < (distance w ε h:ℝ) := by
  have ht := Rat.cast_pos (K := ℝ) |>.mpr (distance_pos hw he h)
  simp only [Segment.closed,band,Set.mem_Icc] at hq
  push_cast at hq
  rw [abs_lt];constructor
  · linarith
  constructor <;> linarith

theorem band_scale {d} {C : Construction d} (hj : C.J = band w ε h)
    (hw : 0 < w) (he : 0 < ε) (q) :
    C.ξ q = 2^h * ((q-1/2)/(ε:ℝ)/w) := by
  unfold Construction.ξ
  rw [hj]
  simp only [band,distance]
  push_cast
  have hl : 0 < (w:ℝ) := Rat.cast_pos.mpr hw
  have hu : 0 < (ε:ℝ) := Rat.cast_pos.mpr he
  rw [show (1/2 + (ε:ℝ)*w/2^h*(4/5)) - (1/2 + (ε:ℝ)*w/2^h*(3/5)) = ε*w/2^h/5 by ring]
  field_simp
  ring

theorem small_band (hw : 0 < w) (he : 0 < ε) (hd : 0 < δ) :
    ∀ᶠ h in atTop, (band w ε h).nontrivial ∧ w/2^h < δ/20 ∧
      ∀ q ∈ (band w ε h).closed, Circuit.inBand δ ε q := by
  have hl : 0 < (ε:ℝ) := Rat.cast_pos.mpr he
  have hu : 0 < (δ:ℝ) := Rat.cast_pos.mpr hd
  filter_upwards [(distance_zero w ε).eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2)),
    (distance_zero w ε).eventually (gt_mem_nhds (by positivity : (0:ℝ)<ε*δ/20))] with h hh hv
  refine ⟨band_nontrivial hw he hh,?_,?_⟩
  · have hx : distance w ε h < ε*δ/20 := by exact_mod_cast (show (distance w ε h:ℝ) < ε*δ/20 from hv)
    apply lt_of_mul_lt_mul_left _ he.le
    rw [← mul_div_assoc,← mul_div_assoc];exact hx
  intro q hq
  obtain ⟨h1,h2⟩ := band_inside hw he hq
  exact ⟨h1.le,by linarith [le_abs_self (q-1/2),show (distance w ε h:ℝ) < ε*δ/20 from hv]⟩

end Calendar
end Competing
