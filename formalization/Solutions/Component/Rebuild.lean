module
public import Solutions.Component.Code

/-! Equality of descriptors determines the entire physical state.
At a live slot equality of the *unclipped* readings accounts for
every other interval that might also respond on that date. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Competing.Memory Function
namespace Competing.Calendar
variable {n t s r j : ℕ} {P : Layout n} {w δ ε : ℚ} {θ : Trim n} {v : Values n} {q : ℝ}

namespace Scene.Match
variable {X : Type} [Fintype X] {C : Circuit X} {a : X}
  {θ : Trim C.n} {v : Values C.n} {x u : Space C.n} {i : Fin C.n}
  {R T : Scene C.layout w δ ε θ v q}

variable (ha : C.Response a) (hp : C.ext C.inp = false) (hc : C.NoCrossSelf)
    (hr : R.Rigid) (hg : T.Rigid) (h : R.Match T) (hx : x ∈ R.S) (hu : u ∈ T.S)
include ha hp hc hr hg h hx hu

theorem raw (ht : settledDay C.n w ≤ t) (hh : R.Live t) (i) :
    R.pre x (t+period C.n) i = T.pre u (t+period C.n) i := by
  have hh' := (h.live t).mp hh
  by_cases hi : C.group i = C.inp
  · rw [R.budget_pre ha hp hx (ht.trans (Nat.le_add_right ..)) (R.live_next.mpr hh) hi,
      T.budget_pre ha hp hu (ht.trans (Nat.le_add_right ..)) (T.live_next.mpr hh') hi,
      budget,budget,(h _).1]
  have hb : half C.n ≤ t := by
    have := (enoughDay _ _).trans ht
    unfold span period at this;omega
  have hv := R.side_mod (R.side hh) ((shrink (cross_phase hb)).trans (pair_shift ..))
  rw [R.raw_eq ha hp hc hx ht hh hi,T.raw_eq ha hp hc hu ht hh' hi,
    h.act hr hg hx hu (R.side hh),h.act hr hg hx hu hv,(h t).1]

theorem high (ht : lateMark C.n w + span C.n ≤ t) (hh : 81/10 ≤ R.Y x t) :
    R.Y x t = T.Y u t := by
  obtain ⟨s,hs,i,he⟩ := R.source hx hh
  have h₁ := at_most i
  unfold lateMark at ht
  let r := t-slot i.succ-period C.n
  have h₂ : t = r+period C.n+slot i.succ := by unfold r;omega
  have h₃ : r+period C.n ≡ s [MOD period C.n] :=
    Nat.ModEq.rfl.add_right_cancel ((congrArg (fun y => y % period C.n) h₂.symm).trans he)
  have h₄ := R.live_next.mp ((R.live_iff h₃).mpr hs)
  have he' := h.raw ha hp hc hr hg hx hu (show settledDay C.n w ≤ r by unfold r;omega) h₄ i
  unfold pre Board.raw at he'
  rw [h₂]
  exact sub_left_inj.mp (div_left_inj₀ R.built.valid.lam.ne' |>.mp he')

theorem gates (ht : lateMark C.n w + span C.n ≤ t) (i) : R.G x t i = T.G u t i := by
  change R.B.z _ (R.Y x t) = T.B.z _ (T.Y u t)
  by_cases hh : R.G x t i = 0
  · by_cases hh' : T.G u t i = 0
    · exact hh.trans hh'.symm
    rw [h.symm.high ha hp hc hg hr hu hx ht (T.cutoff hh')]
  rw [h.high ha hp hc hr hg hx hu ht (R.cutoff hh)]

theorem delayed (ht : lateMark C.n w + 2*span C.n ≤ t) : R.orbit x t = T.orbit u t := by
  have hh : memory C.n+3 ≤ t := by unfold lateMark settledDay at ht;omega
  refine R.built.matching (q := q) (v := v) (R.comp.valid hx) (T.comp.valid hu) hh ?_
  intro s hs _
  refine ⟨?_,fun i => h.gates ha hp hc hr hg hx hu (t := s) (by omega) i⟩
  change R.V x s = T.V u s
  rw [R.mark_eq ha hx Nat.ModEq.rfl,T.mark_eq ha hu Nat.ModEq.rfl,(h s).1]

theorem same : x = u := by
  let k := lateMark C.n w + 2*span C.n
  obtain ⟨z,hz,hz'⟩ := R.comp.surj.iterate k hx
  obtain ⟨y,hy,hy'⟩ := T.comp.surj.iterate k hu
  have he := h.delayed ha hp hc hr hg hz hy (Nat.le_mul_of_pos_left k (length_pos C.n))
  rw [← hz',← hy']
  unfold orbit at he
  rw [iterate_mul] at he
  exact he

end Scene.Match
end Competing.Calendar
