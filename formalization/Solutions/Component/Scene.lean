module
public import Solutions.Component.Trap
public import Solutions.Kick.Control

/-! The observed states at a fixed residue come from a compact
component of the L-step map. All observations and delayed equations
here refer to the word arm with its actual priority order. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Competing.Memory Function
namespace Competing.Calendar
variable {n t s : ℕ} {P : Layout n} {w κ δ ε : ℚ} {θ : Trim n} {v : Values n} {q : ℝ}

def baseF (P : Layout n) (w δ ε : ℚ) (θ : Trim n) (v : Values n) (q : ℝ) : Space n → Space n :=
  ((((P.board w δ).apparatus ε θ).arm v).real.fluid q)^[period n]

def Scene (P : Layout n) (w δ ε : ℚ) (θ : Trim n) (v : Values n) (q : ℝ) :=
  {p : ℚ × Set (Space n) // Kick.Tuned P w p.1 δ ∧ (P.board w δ).Built ε θ ∧
    Circuit.inBand δ ε q ∧ Component (baseF P w δ ε θ v q) p.2}

namespace Scene
variable (R : Scene P w δ ε θ v q) {x u : Space n}

abbrev error := R.val.1
abbrev S := R.val.2
theorem tuned : Kick.Tuned P w R.error δ := R.property.1
include R in
theorem built : (P.board w δ).Built ε θ := R.property.2.1
include R in
theorem band : Circuit.inBand δ ε q := R.property.2.2.1
theorem comp : Component (baseF P w δ ε θ v q) R.S := R.property.2.2.2

abbrev B (_R : Scene P w δ ε θ v q) := P.board w δ
abbrev A := R.B.apparatus ε θ
abbrev D := (R.A.arm v).real
abbrev β := R.A.β q
abbrev F (_R : Scene P w δ ε θ v q) := baseF P w δ ε θ v q
def orbit (x : Space n) (t) := (R.D.fluid q)^[t] x
def Y (x : Space n) (t) := R.A.y q (R.orbit x t)
def V (x : Space n) (t) := read (-R.Y x t)
def G (x : Space n) := R.B.gates (R.Y x)

theorem par : R.β ∈ Set.Icc (0:ℝ) (δ/20) := R.built.parameter R.band
include R in
theorem delta : 0 < (δ:ℝ) := Rat.cast_pos.mpr R.tuned.delta
theorem cf : Continuous R.F := (R.D.fluid_continuous q).iterate _
theorem cy (t) : Continuous fun x => R.Y x t :=
  by
    have h : Continuous fun x : Space n => (q,R.orbit x t) :=
      continuous_const.prodMk ((R.D.fluid_continuous q).iterate t)
    have hh := R.A.continuous_y.comp h
    unfold Function.comp at hh
    exact hh
theorem cv (t) : Continuous fun x => R.V x t :=
  continuous_const.min ((R.cy t).neg.max continuous_const)
theorem cg (t i) : Continuous fun x => R.G x t i :=
  continuous_const.min ((((R.cy t).sub continuous_const).div_const _).max continuous_const)
theorem unit (x t) : R.V x t ∈ Set.Icc (0:ℝ) 1 := read_le _
theorem gates (x t i) : R.G x t i ∈ Set.Icc (0:ℝ) 1 := read_le _

theorem delay (hx : x ∈ R.S) (ht : memory n+3 ≤ t) :
    R.Y x t = R.B.base (R.V x) R.β t + R.B.passive (R.Y x) t :=
  (R.built.legal.whittle R.built.balanced ht (R.comp.valid hx) v q).trans
    (R.built.delayed (fun _ => R.unit x _) (R.Y x) q)

theorem track (hx : x ∈ R.S) (b) :
    Track R.B (R.V x) (R.Y x) (memory n+3) b 1 R.β 0 := by
  refine ⟨R.built.valid,by norm_num,R.built.quota R.band,le_rfl,fun s _ _ => R.unit _ _,
    fun s _ _ => ⟨1,by norm_num,rfl⟩,?_⟩
  intro s hs _
  rw [R.delay hx (by omega),sub_self,abs_zero]

theorem advance (x t k) : R.orbit (R.F^[k] x) t = R.orbit x (t+period n*k) := by
  rw [orbit,orbit,iterate_add_apply,iterate_mul];rfl

theorem align (hx : x ∈ R.S) (he : t ≡ s [MOD period n]) :
    ∃ u ∈ R.S, R.orbit u s = R.orbit x t := by
  rcases le_total s t with hh|hh
  · obtain ⟨k,hk⟩ := (Nat.modEq_iff_dvd' hh).mp he.symm
    exact ⟨_,R.comp.maps.iterate k hx,by rw [R.advance,← hk,Nat.add_sub_of_le hh]⟩
  obtain ⟨k,hk⟩ := (Nat.modEq_iff_dvd' hh).mp he
  obtain ⟨u,hu,rfl⟩ := R.comp.surj.iterate k hx
  exact ⟨_,hu,by rw [R.advance,← hk,Nat.add_sub_of_le hh]⟩

theorem advance_v (x t k) : R.V (R.F^[k] x) t = R.V x (t+period n*k) := by
  rw [V,Y,R.advance];rfl

theorem align_v (hx : x ∈ R.S) (he : t ≡ s [MOD period n]) :
    ∃ u ∈ R.S, R.V u s = R.V x t := by
  obtain ⟨u,hu,h⟩ := R.align hx he
  exact ⟨u,hu,by rw [V,Y,h];rfl⟩

theorem align_g (hx : x ∈ R.S) (he : t ≡ s [MOD period n]) :
    ∃ u ∈ R.S, R.G u s = R.G x t := by
  obtain ⟨u,hu,h⟩ := R.align hx he
  exact ⟨u,hu,by funext i;change R.B.z _ (R.Y u s) = _;rw [Y,h];rfl⟩

end Scene
end Competing.Calendar
