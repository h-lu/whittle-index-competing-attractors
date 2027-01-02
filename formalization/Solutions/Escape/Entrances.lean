module
public import Solutions.Escape.Trace
public import Solutions.Excursion.Regions

/-! Every recurrent class has a zero-cost passage to one of the
two distinguished orbits. All quotas on the constructed outer
interval, including the endpoint at one half, are covered. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Competing.Memory Function
namespace Competing.Calendar
variable {n t s r j : ℕ} {P : Layout n} {w δ ε : ℚ} {θ : Trim n} {v : Values n} {q : ℝ}

namespace Scene
variable {R : Scene P w δ ε θ v q} {x : Space n} {y : ℕ → ℝ} {k : ℕ} {e r₀ : ℝ}


theorem neutral (hx : x ∈ R.S) (hn : ∀ t, ¬R.Live t) : x = R.A.π := by
  let a := memory n+3+2*span n
  obtain ⟨z,hz,he⟩ := R.comp.surj.iterate a hx
  let t := period n*a
  have ht : memory n+3+2*span n ≤ t := Nat.le_mul_of_pos_left _ (length_pos n)
  have hv (u) : R.V z u = 0 := R.dead (hn u) hz
  have hu : R.orbit z t = x := by
    unfold orbit t
    rw [iterate_mul];exact he
  have hl := span_eq n
  have hd := R.built.legal.stochastic v
  have hh := R.comp.valid hz
  rw [← hu]
  refine R.built.legal.silent_lands (q := q) (x := R.orbit z) (u := R.V z) (t := t)
    (by omega) (Arm.iter_simplex hd q hh _) (fun s hs _ => R.built.generated hh q v s (by omega)) ?_
  intro s hs _
  have hb := (R.track hz s).off R.tuned.stable (by omega) le_rfl (fun r _ _ => hv r)
  refine ⟨hv s,hb.trans ?_⟩
  change 8 ≤ (R.B.width (d0 (2*n)):ℝ)
  rw [R.B.width₀]
  exact_mod_cast R.built.valid.enough

end Scene
end Competing.Calendar

namespace Competing.Calendar.Logic.Table
open Gate
variable {Y : Type} [Fintype Y] {U : Table Y} {w κ δ ε : ℚ} {q : ℝ} {θ : Trim U.circuit.n}
  {v : Values U.circuit.n} {T : SetUp U.circuit.n} {x : Space U.circuit.n}
  {R : Scene U.circuit.layout w δ ε θ v q}

theorem terminal_cases (hg : U.Gains) (hd : U.P.Decays) (hx : R.Sink x) :
    x = R.A.π ∨ ∃ r < period U.circuit.n, x = U.circuit.trace lit w δ ε θ q r := by
  by_cases hh : ∃ t, R.Live t
  · obtain ⟨t,ht⟩ := hh
    obtain ⟨s,hs,he⟩ := lateDate U.circuit.n t (lateMark U.circuit.n w)
    exact Or.inr (Station.identify (t := s) ⟨hg,hd,hx,(R.live_iff he).mpr ht,hs⟩)
  exact Or.inl (Scene.neutral hx.1 (not_exists.mp hh))

theorem entrances (hg : U.Gains) (hd : U.P.Decays)
    (hw : Kick.Tuned U.circuit.layout w κ δ)
    (ht : U.circuit.Config lit w δ ε θ T) :
    (U.circuit.model lit w δ ε θ T).allEntrances := by
  let C := U.circuit.model lit w δ ε θ T
  let v := U.circuit.values lit w δ ε
  have hD : C.D.Stochastic := ht.built.legal.stochastic v
  have hP : C.D.positive := ht.built.legal.pos v
  intro q hq E hE
  have hf : C.D.finiteChain q := (inventory hg hd w δ ε θ v q).finite
    U.response U.pure U.local_control hw ht.built (ht.range q hq)
  obtain ⟨z,hz⟩ := hE.nonempty
  obtain ⟨x,hx,he⟩ := hf.terminal hD hP (hE.simplex hD hz)
  obtain ⟨R,hr⟩ := Circuit.scene (v := v) hw ht.built (ht.range q hq) hx.1
  have hh {F} (hm : x ∈ F) : C.D.between q E F = 0 :=
    le_antisymm ((C.D.between_le q hz hm).trans_eq he) (Arm.between_nonneg hD hP ..)
  rcases terminal_cases hg hd (R := R) (x := x) ⟨hr,hf,hx⟩ with h|⟨r,hl,hy⟩
  · left
    apply hh
    rw [Finset.mem_singleton]
    exact h.trans (Circuit.packed_pi R.A v T).symm
  right
  apply hh
  rw [ht.sites hq,hy]
  exact mem_image_of_mem _ (mem_range.mpr hl)

end Competing.Calendar.Logic.Table
