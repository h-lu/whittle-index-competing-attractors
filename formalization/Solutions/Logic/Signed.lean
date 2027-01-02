module
public import Solutions.Logic.Mute

/-! The first and final differences contract when the common
offset is nonpositive. This treats both signs of both channels. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Function
open scoped Classical
namespace Competing.Calendar.Logic
variable {Y : Type} [Fintype Y]

open Gate
variable {d : ℕ} {f : V d → V d} {S : Set (V d)} {U : Table Y} {m : ℝ} {z : V d → Row Y}
  {x u : V d}

theorem signed_halves {a : ℝ} (ha : a ≤ 0) (r : ℝ) :
    |read (a+r/2)-read (a-r/2)| ≤ |r|/2 := by
  rcases le_total 0 r with hr|hr
  · rw [abs_of_nonneg hr,read_zero (by linarith : a-r/2 ≤ 0),
      sub_zero,abs_of_nonneg (read_le _).1]
    exact (min_le_right ..).trans (max_le (by linarith) (by linarith))
  rw [abs_of_nonpos hr,read_zero (by linarith : a+r/2 ≤ 0),
    zero_sub,abs_neg,abs_of_nonneg (read_le _).1]
  exact (min_le_right ..).trans (max_le (by linarith) (by linarith))

namespace Flow
variable (h : Flow U m f S z)
include h

theorem vanish (c : Bool → Gate Y) (e : V d → ℝ) (he : ∀ x ∈ S, e x ≤ 0)
    (hu : ∀ x ∈ S, ∀ b, z (f x) (c b) = read (e x + sgn b * delta (z x) c / 2)) :
    ∀ x ∈ S, ∀ b, z x (c b) = 0 := by
  have hz : ∀ x ∈ S, delta (z x) c = 0 := by
    refine halves h.H (g := fun x => delta (z x) c)
      ((h.cont _).sub (h.cont _)) fun x hx => ?_
    unfold delta
    rw [hu x hx,hu x hx]
    rw [show sgn true = 1 by norm_num [sgn,sign],
      show sgn false = -1 by norm_num [sgn,sign],one_mul,neg_one_mul,neg_div,← sub_eq_add_neg]
    exact signed_halves (he x hx) (delta (z x) c)
  intro x hx b
  obtain ⟨y,hy,rfl⟩ := h.H.onto hx
  rw [hu y hy,hz y hy,mul_zero,zero_div,add_zero]
  exact read_zero (he y hy)

theorem low_bias (hx : x ∈ S) : z x power - 1 - 20*z x mute ≤ 0 := by
  linarith [h.cap hx power,h.nonneg hx mute]

theorem signed (hw : ∀ x ∈ S, z x weight = 0)
    (ho : ∀ x ∈ S, ∀ i, z x (work (U.P.out i)) = 0) (i) :
    ∀ x ∈ S, ∀ b, z x (first i b) = 0 ∧ z x (toggle i b) = 0 ∧
      z x (finalPair i b) = 0 := by
  let e (x : V d) := z x power-1-20*z x mute
  have he (x) (hx : x ∈ S) : e x ≤ 0 := h.low_bias hx
  have h₁ : ∀ x ∈ S, ∀ b, z x (first i b) = 0 := by
    refine h.vanish _ e he fun x hx b => ?_
    obtain ⟨y,hy⟩ := h.apply hx (b := first i b) (by simp)
    rw [hy,Table.eqn,guardAt,hw x hx]
    unfold e;congr 1;ring
  have h₂ (b) : ∀ x ∈ S, z x (toggle i b) = 0 := by
    refine h.force (by simp) fun x hx _ => ?_
    rw [Table.eqn,guardAt,ho x hx,hw x hx,delta,h₁ x hx,h₁ x hx]
    exact read_zero (by linarith [h.low_bias hx])
  have h₃ : ∀ x ∈ S, ∀ b, z x (finalPair i b) = 0 := by
    refine h.vanish _ e he fun x hx b => ?_
    obtain ⟨y,hy⟩ := h.apply hx (b := finalPair i b) (by simp)
    have hd : delta (z x) (toggle i) = 0 := by rw [delta,h₂ _ x hx,h₂ _ x hx,sub_self]
    rw [hy,Table.eqn,guardAt,hw x hx,hd]
    unfold e;congr 1;ring
  exact fun x hx b => ⟨h₁ x hx b,h₂ b x hx,h₃ x hx b⟩

end Flow
end Competing.Calendar.Logic
