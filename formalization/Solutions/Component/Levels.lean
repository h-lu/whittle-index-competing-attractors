module
public import Solutions.Component.Slide

/-! Classification of marker levels, uniformly on each component.
Exactly the same value occurs at every date in a residue. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Competing.Memory Function
namespace Competing.Calendar
variable {n t s r j : ℕ} {P : Layout n} {w δ ε : ℚ} {θ : Trim n} {v : Values n} {q : ℝ}

def middle (δ : ℚ) (β : ℝ) := ((δ:ℝ)-β)/(2*(δ:ℝ))

namespace Scene
variable (R : Scene P w δ ε θ v q) {x u : Space n}

def mark (t) := R.V R.comp.nonempty.choose t

theorem mark_unit (t) : R.mark t ∈ Set.Icc (0:ℝ) 1 := R.unit ..

theorem mid_range : middle δ R.β ∈ Set.Icc (19/40:ℝ) (1/2) := by
  have hd := R.delta
  rw [middle,Set.mem_Icc,le_div_iff₀ (by positivity),div_le_iff₀ (by positivity)]
  constructor <;> linarith [R.par.1,R.par.2]

theorem mark_live : R.Live t ↔ 0 < R.mark t := by
  refine ⟨fun h => lt_trans (by norm_num : (0:ℝ)<35/100)
    (h _ R.comp.nonempty.choose_spec),fun h => ?_⟩
  exact R.live R.comp.nonempty.choose_spec h.ne'

section Levels
variable {X : Type} [Fintype X] {C : Circuit X} {a : X}
  {θ : Trim C.n} {v : Values C.n} {x u : Space C.n} {i : Fin C.n}
  (R : Scene C.layout w δ ε θ v q)

variable (ha : C.Response a)
include ha

theorem classified (t) :
    ∃ b ∈ ({0,middle δ R.β,1} : Set ℝ), ∀ x ∈ R.S, ∀ s, s ≡ t [MOD period C.n] →
      R.V x s = b := by
  by_cases h : R.Live t
  case neg =>
    exact ⟨0,by simp,fun _ hx _ hs => R.dead (mt (R.live_iff hs).mp h) hx⟩
  by_cases hh : ∃ x ∈ R.S, ∃ s, s ≡ t [MOD period C.n] ∧ 65/100 ≤ R.V x s
  · obtain ⟨x,hx,s,hs,hv⟩ := hh
    exact ⟨1,by simp,fun _ hu _ he => R.full ha hx hv hu (he.trans hs.symm)⟩
  push Not at hh
  obtain ⟨b,hb,hb'⟩ := lateDate C.n t (lateMark C.n w)
  have he (x) (hx : x ∈ R.S) (r) (hr : b ≤ r) (hp : r ≡ b [MOD period C.n]) :=
    R.affine ha hx (hb.trans hr) ((R.live_iff (hp.trans hb')).mpr h)
      (by linarith only [hh x hx r (hp.trans hb')])
  obtain ⟨x,hx,hmax⟩ := R.greatest b
  obtain ⟨u,hu,hmin⟩ := R.least b
  have hs : span C.n ≤ b := by have := mark_bounds C.n w;omega
  have h1 := extreme_level hs R.delta (he x hx) (Or.inl (hmax x hx))
  have h2 := extreme_level hs R.delta (he u hu) (Or.inr (hmin u hu))
  exact ⟨middle δ R.β,by simp,fun y hy r hr =>
    le_antisymm ((hmax y hy _ (hr.trans hb'.symm)).trans_eq h1)
      (h2.symm.trans_le (hmin y hy _ (hr.trans hb'.symm)))⟩

theorem mark_eq (hx : x ∈ R.S) (he : s ≡ t [MOD period C.n]) : R.V x s = R.mark t := by
  obtain ⟨_,_,h⟩ := R.classified ha t
  exact (h x hx s he).trans (h _ R.comp.nonempty.choose_spec t Nat.ModEq.rfl).symm

theorem same (he : s ≡ t [MOD period C.n]) : R.mark s = R.mark t :=
  R.mark_eq ha R.comp.nonempty.choose_spec he

theorem levels (t) : R.mark t ∈ ({0,middle δ R.β,1} : Set ℝ) := by
  obtain ⟨b,hb,h⟩ := R.classified ha t
  rwa [mark,h _ R.comp.nonempty.choose_spec _ Nat.ModEq.rfl]

end Levels
end Scene
end Competing.Calendar
