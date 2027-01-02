module
public import Solutions.Atlas.Band
public import Solutions.Spectrum.Locate

/-! At an irrational quota a rational-linear functional can vanish on
the rationals and take value one at the quota. Sliding in this direction
preserves every rational equality, including any zero prefix margins. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Filter Topology
namespace Competing.Atlas
variable {d k : ℕ} {q : ℝ} {x : V d} {A : RationalArm d}

structure Direction (q : ℝ) where
  b : ℝ →ₗ[ℚ] ℚ
  zero : ∀ u : ℚ, b u = 0
  unit : b q = 1

theorem direction (h : Irrational q) : Nonempty (Direction q) := by
  obtain ⟨L,hL⟩ := rat_retraction
  let F := LinearMap.id (R := ℚ) (M := ℝ) - (Algebra.linearMap ℚ ℝ).comp L
  have hf (z : ℝ) : F z = z - (L z:ℝ) := rfl
  have hn : F q ≠ 0 := sub_ne_zero.mpr (h.ne_rat (L q))
  refine ⟨L.comp ((LinearMap.mulLeft ℚ (F q)⁻¹).comp F),fun u => ?_,?_⟩
  · simp only [LinearMap.comp_apply,hf (u:ℝ),hL,sub_self,map_zero]
  · simp only [LinearMap.comp_apply,LinearMap.mulLeft_apply,inv_mul_cancel₀ hn]
    simpa using hL 1

namespace Direction
variable (B : Direction q)

def shift (u : ℝ) : ℝ →ₗ[ℚ] ℝ := LinearMap.id + B.b.smulRight (u-q)
theorem shift_eq (u z : ℝ) : B.shift u z = z + (B.b z:ℝ) * (u-q) := by
  simp [shift,Rat.smul_def]

@[simp] theorem quota (u : ℝ) : B.shift u q = u := by rw [shift_eq,B.unit]; simp
@[simp] theorem base (z : ℝ) : B.shift q z = z := by simp [shift_eq]
@[simp] theorem fixed (u : ℝ) (z : ℚ) : B.shift u z = z := by simp [shift_eq,B.zero]

theorem continuous (z : ℝ) : Continuous (fun u => B.shift u z) := by
  simp only [shift_eq]
  fun_prop

def slide (u : ℝ) (x : V d) : V d := vec fun i => B.shift u (x i)
@[simp] theorem apply (u : ℝ) (x : V d) (i : State d) : B.slide u x i = B.shift u (x i) := rfl
@[simp] theorem self (x : V d) : B.slide q x = x := by ext; simp

theorem valid (hx : simplex x) : ∀ᶠ u in 𝓝 q, simplex (B.slide u x) := by
  have h : ∀ᶠ u in 𝓝 q, ∀ i, 0 ≤ B.shift u (x i) := by
    refine eventually_all.mpr fun i => ?_
    rcases (hx.1 i).eq_or_lt with hi|hi
    · simp [← hi]
    exact ((B.continuous _).continuousAt.eventually (lt_mem_nhds (by simpa using hi))).mono
      fun _ hu => le_of_lt hu
  filter_upwards [h] with u hu
  refine ⟨hu,?_⟩
  unfold mass
  simp only [apply]
  rw [← map_sum,← mass,hx.2]
  simpa using B.fixed u 1

theorem cut (z : ℝ) :
    ∀ᶠ u in 𝓝 q, max (u-B.shift u z) 0 = B.shift u (max (q-z) 0) := by
  rcases lt_trichotomy q z with h|h|h
  · have ht := (continuous_id.continuousAt (x := q)).eventually_lt
      ((B.continuous z).continuousAt) (by simpa using h)
    filter_upwards [ht] with u hu
    dsimp only [id] at hu
    rw [max_eq_right (sub_nonpos.mpr (le_of_lt hu)),max_eq_right (sub_nonpos.mpr h.le),map_zero]
  · simp [← h]
  · have ht := ((B.continuous z).continuousAt (x := q)).eventually_lt
      continuous_id.continuousAt (by simpa using h)
    filter_upwards [ht] with u hu
    dsimp only [id] at hu
    rw [max_eq_left (sub_nonneg.mpr (le_of_lt hu)),max_eq_left (sub_nonneg.mpr h.le),
      map_sub,quota]

theorem step (A : RationalArm d) (hx : simplex x) :
    ∀ᶠ u in 𝓝 q, A.real.fluid u (B.slide u x) = B.slide u (A.real.fluid q x) := by
  have h (i : State d) : ∀ᶠ u in 𝓝 q,
      Arm.allocation u (B.slide u x) i = B.shift u (Arm.allocation q x i) := by
    filter_upwards [B.valid hx,B.cut (before x i),B.cut (through x i)] with u hu hb ht
    rw [alloc hu,alloc hx,map_sub,← hb,← ht]
    simp only [before,through,apply,map_sum]
  filter_upwards [eventually_all.mpr h] with u hu
  ext j
  rw [Arm.fluid_apply,apply,Arm.fluid_apply,map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [map_sum]
  refine sum_congr rfl fun a _ => ?_
  have hz : z u (B.slide u x) i a = B.shift u (z q x i a) := by
    cases a <;> simp [z,hu]
  rw [hz,mul_comm,mul_comm (z _ _ _ _)]
  change (A.transition a i j : ℝ) * _ = B.shift u ((A.transition a i j : ℝ) * _)
  rw [← Rat.smul_def,← Rat.smul_def,map_smul]

theorem side {r z : ℝ} (h : z = 0 ∨ 4*r < |z|) (hr : 0 < r) :
    ∀ᶠ u in 𝓝 q, Side r z (B.shift u z) := by
  rcases h with he|he
  · exact .of_forall fun u => Or.inl ⟨he,by rw [he,map_zero]⟩
  rcases lt_abs.mp he with hp|hp
  · exact ((B.continuous z).continuousAt.eventually
      (lt_mem_nhds (by simpa using hp))).mono fun _ ht => Or.inr (Or.inl ⟨by linarith,ht⟩)
  have hq : B.shift q z < -(4*r) := by rw [base]; linarith
  exact ((B.continuous z).continuousAt.eventually (gt_mem_nhds hq)).mono
    fun _ ht => Or.inr (Or.inr ⟨by linarith,ht⟩)

end Direction
end Competing.Atlas
