module
public import Solutions.Logic.Power

/-! A positive latch crossing commits on the whole component.
The suppression bit is therefore constant before the signed
signals have been classified. -/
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

namespace Flow
variable (h : Flow U m f S z)
include h

theorem pair_unit (hx : x ∈ S) (c : Bool → Gate Y) :
    |delta (z x) c| ≤ 1 := by
  unfold delta
  rw [abs_le]
  constructor <;> linarith [h.nonneg hx (c true),h.nonneg hx (c false),
    h.cap hx (c true),h.cap hx (c false)]

theorem fired : ∀ x ∈ S, z x fire = 0 := by
  refine h.force (by simp) fun x hx y => ?_
  rw [Table.eqn];exact read_zero (by linarith [h.limit x hx])

theorem mute_value (hg : U.Gains) :
    ∃ b, Bit b ∧ (∀ x ∈ S, z x mute = b) ∧
      (b = 1 ↔ ∀ x ∈ S, z x (latch true) = 1) := by
  have h1 (x) (hx : x ∈ S) (hv : 1/20 ≤ z x (latch true)) : z (f x) (latch true) = 1 := by
    obtain ⟨y,hy⟩ := h.apply hx (b := latch true) (by simp)
    rw [hy,Table.eqn,sgn,sign,ite_eq_left rfl,ite_eq_left rfl,Rat.cast_one]
    apply read_one
    linarith only [mul_le_mul hg.lock hv (by norm_num) (by linarith [hg.lock]),
      (abs_le.mp (h.pair_unit hx carry)).1,h.cap hx (offsetGate true),h.nonneg hx (ready 19)]
  by_cases ht : ∃ x ∈ S, 1/20 ≤ z x (latch true)
  · obtain ⟨x,hx,hv⟩ := ht
    have hall (u) (hu : u ∈ S) : 1/20 ≤ z u (latch true) :=
      h.H.above (h.cont (latch true)) (fun w hw hh => by rw [h1 w hw hh];norm_num) hx hv hu
    have hh (v) (hv : v ∈ S) : z v (latch true) = 1 := by
      obtain ⟨u,hu,rfl⟩ := h.H.onto hv
      exact h1 u hu (hall u hu)
    refine ⟨1,Or.inr rfl,h.force (by simp) ?_,⟨fun _ => hh,fun _ => rfl⟩⟩
    intro u hu y
    rw [Table.eqn,hh u hu];exact read_one (by norm_num)
  push Not at ht
  refine ⟨0,Or.inl rfl,h.force (by simp) ?_,?_⟩
  · intro u hu y
    rw [Table.eqn]
    exact read_zero (by linarith [ht u hu])
  obtain ⟨u,hu⟩ := h.H.nonempty
  constructor <;> intro hh
  · norm_num at hh
  linarith [hh u hu,ht u hu]

theorem weight_zero {p b} (hp : Power p) (hb : Bit b)
    (hz : ∀ x ∈ S, z x power = p) (ht : ∀ x ∈ S, z x mute = b) :
    ∀ x ∈ S, z x weight = 0 := by
  refine halves h.H (h.cont weight) fun x hx => ?_
  obtain ⟨y,hy⟩ := h.apply hx (b := weight) (by simp)
  rw [abs_of_nonneg (h.nonneg (h.H.maps hx) weight),abs_of_nonneg (h.nonneg hx weight),
    hy,Table.eqn,h.ready_all hp hz _ x hx,hz x hx,ht x hx]
  refine (min_le_right ..).trans (max_le ?_ (by linarith [h.nonneg hx weight]))
  have hh := hb.unit.1
  rcases hp with rfl|rfl|rfl <;> norm_num [active,read,Memory.clip] <;> linarith

theorem clock_value {p b} (hg : U.Gains) (hp : Power p) (hb : Bit b)
    (hz : ∀ x ∈ S, z x power = p) (ht : ∀ x ∈ S, z x mute = b) :
    ∃ c, Bit c ∧ (p ≠ 1 → c = 0) ∧ ∀ x ∈ S, z x clock = c := by
  by_cases hp' : p = 1
  · subst p
    have h1 (x) (hx : x ∈ S) : z (f x) clock = read (U.R*z x clock + 2*b) := by
      obtain ⟨y,hy⟩ := h.apply hx (b := clock) (by simp)
      rw [hy,Table.eqn,hz x hx,ht x hx,sub_self,mul_zero,add_zero]
    obtain ⟨c,hc,_,he⟩ := fixed_scalar h.H (h.cont clock)
      (show 1 < (U.R:ℝ) by linarith [hg.rate]) h1
    refine ⟨c,?_,by simp,he⟩
    rcases hc with hc|hc|hc
    · exact Or.inl hc
    · obtain ⟨u,hu⟩ := h.H.nonempty
      exact Or.inl (le_antisymm (hc.trans_le (div_nonpos_of_nonpos_of_nonneg
        (by linarith [hb.unit.1]) (by linarith [hg.rate]))) ((h.nonneg hu _).trans_eq (he u hu)))
    exact Or.inr hc
  refine ⟨0,Or.inl rfl,fun _ => rfl,h.force (by simp) ?_⟩
  intro x hx y
  rw [Table.eqn,hz x hx,ht x hx]
  apply read_zero
  have h2 := hg.rate
  linarith only [mul_le_of_le_one_right (by linarith : 0 ≤ (U.R:ℝ)) (h.cap hx clock),
    mul_le_mul_of_nonneg_left (hp.small hp') (by linarith : 0 ≤ 4*(U.R:ℝ)+10),h2,hb.unit.2]

end Flow
end Competing.Calendar.Logic
