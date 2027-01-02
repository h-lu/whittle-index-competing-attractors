module
public import Solutions.Escape.Fan

/-! Reduction of the terminal test to the exact equation of
a single constant logical row. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Function
open scoped Classical
namespace Competing.Calendar.Logic
variable {Y : Type} [Fintype Y]

namespace Table
open Gate
variable {U : Table Y} {w δ ε : ℚ} {q : ℝ} {t s : ℕ}
  {θ : Trim U.circuit.n} {v : Values U.circuit.n} {x u : Space U.circuit.n}
  {R : Scene U.circuit.layout w δ ε θ v q}


structure Station (R : Scene U.circuit.layout w δ ε θ v q) (x : Space U.circuit.n) (t : ℕ) : Prop where
  gains : U.Gains
  decay : U.P.Decays
  sink : R.Sink x
  live : R.Live t
  late : lateMark U.circuit.n w ≤ t

namespace Station
variable (h : Station R x t)
include h

theorem full : R.mark t = 1 := h.sink.one U.response h.live
theorem sole : R.Sole t := ⟨h.live,fun _ => single h.sink h.live⟩

theorem aligned (he : s ≡ t [MOD period U.circuit.n]) :
    R.act x s = R.act x t := by
  obtain ⟨z,hz,hz'⟩ := R.align_act h.sink.1 he
  obtain ⟨k,hk⟩ := logical R h.gains h.decay h.live
  rw [← hz',hk z hz,hk x h.sink.1]

theorem raw (he : s ≡ t [MOD period U.circuit.n]) (hl : t ≤ s) (i)
    (hi : U.circuit.group i ≠ input) :
    R.pre x (s+period U.circuit.n) i =
      U.eqn (R.act x t) 0 1 (U.circuit.group i) := by
  have hu : R.Sole s := ⟨(R.live_iff he).mpr h.live,fun _ hs => (h.sole.2 _ hs).trans he.symm⟩
  have hd : settledDay U.circuit.n w ≤ s := by
    have hy := h.late
    unfold lateMark at hy;omega
  have hz : half U.circuit.n ≤ s := by unfold settledDay span period at hd;omega
  obtain ⟨ha,hb⟩ := hu.back_off hz
  rw [R.raw_eq U.response U.pure U.local_control h.sink.1 hd hu.1 hi,
    R.off h.sink.1 ha hb,h.aligned he,R.same U.response he,h.full,U.equation]

theorem fixed (i) (hi : i ≠ input) :
    R.act x t i = read (U.eqn (R.act x t) 0 1 i) := by
  have hr := R.physical U.response U.pure U.local_control h.sink.1
    (R.side (R.live_next.mpr h.live)) (U.circuit.first i)
  rw [R.reads,h.raw Nat.ModEq.rfl le_rfl _ ((U.circuit.first_group i).trans_ne hi),
    U.circuit.first_group,h.aligned (s := t+period U.circuit.n) (by simp [Nat.ModEq])] at hr
  exact hr.symm

theorem test {g d} (hg : g ≠ input) (hd : d ≠ input) (ho : g ≠ fire)
    (hf : ∀ i, i ≠ g → i ≠ d → U.circuit.coef g i false = 0)
    (ha : (2:ℝ) ≤ U.circuit.coef g g false)
    (hc : U.eqn (R.act x t) 0 1 g ∈ Set.Icc (0:ℝ) (3/4))
    (hb : U.eqn (R.act x t) 0 1 d ≤ -1/10) : False := by
  apply Scene.Spike.excluded (x := x) (s := t) (R := R) (g := g) _ U.response
  refine ⟨h.sink,h.sole,h.late,ho,ha,?_,?_⟩
  · intro s he hl i hi
    rwa [h.raw he hl i (hi.trans_ne hg),hi]
  intro s he hl i hi
  by_cases hi' : U.circuit.group i = d
  · right
    rwa [h.raw he hl i (hi'.trans_ne hd),hi']
  exact Or.inl (hf _ hi hi')

theorem rest : Rest (R.act x t) 1 (R.act x t mute) (R.act x t clock) := by
  have H := flow R h.live
  obtain ⟨p,hp,he,hz⟩ := H.level (possible R t)
  have := he h.full
  subst p
  obtain ⟨b,hb,ht,_⟩ := H.mute_value h.gains
  obtain ⟨c,_,_,hk⟩ := H.clock_value h.gains hp hb hz ht
  have hh := H.tape_state hz ht (fun _ hx => R.inp_avg U.response U.pure hx h.live)
  obtain ⟨_,ho⟩ := H.settled h.decay hp hb hz ht hh
  have hx := h.sink.1
  rw [ht x hx,hk x hx]
  exact H.comparison hp hb hz ht hk ho x hx

end Station
end Table
end Competing.Calendar.Logic
