module
public import Solutions.Logic.Latch

/-! Interface to the decay proof for the register subsystem at
constant power, mute and reader values. All work updates are those
of the finite rational array. No condition on a transient is used. -/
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


namespace Program
variable (P : Program Y)

def Settles (p b t : ℝ) (v : Y → ℝ) : Prop :=
  (∀ i, v (P.out i) = 0) ∧
  ∀ {n : ℕ} {F : V n → V n} {T : Set (V n)}, Component F T →
    ∀ r : V n → Y → ℝ, (∀ i, Continuous fun x => r x i) →
      (∀ x ∈ T, ∀ i, r x i ∈ Set.Icc (0:ℝ) 1) →
      (∀ x ∈ T, ∀ i, r (F x) i = Calendar.read (P.step p (active p) t b (r x) i)) →
      ∀ x ∈ T, r x = v

def Decays : Prop :=
  ∀ p b t, Power p → Bit b → t ∈ Set.Icc (0:ℝ) 1 → ∃ v, P.Settles p b t v

def normal (p b t : ℝ) : Y → ℝ :=
  if h : ∃ v, P.Settles p b t v then h.choose else 0

theorem Decays.still {P : Program Y} (h : P.Decays) {p b t : ℝ}
    (hp : Power p) (hb : Bit b) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    P.Settles p b t (P.normal p b t) := by
  have hh := h p b t hp hb ht
  rw [normal,dite_eq_left hh]
  exact hh.choose_spec

end Program

namespace Flow
variable (h : Flow U m f S z)
include h

theorem settled {p b t} (hd : U.P.Decays) (hp : Power p) (hb : Bit b)
    (hz : ∀ x ∈ S, z x power = p) (ht : ∀ x ∈ S, z x mute = b)
    (hi : ∀ x ∈ S, z x tape = t) :
    (∀ x ∈ S, z x ∘ work = U.P.normal p b t) ∧
    (∀ x ∈ S, ∀ i, z x (work (U.P.out i)) = 0) := by
  obtain ⟨u,hu⟩ := h.H.nonempty
  have hu' := h.unit u hu tape
  rw [hi u hu] at hu'
  obtain ⟨h₀,h₁⟩ := hd.still hp hb hu'
  have he : ∀ x ∈ S, z x ∘ work = U.P.normal p b t := by
    refine h₁ h.H (fun x => z x ∘ work) (fun i => h.cont (work i))
      (fun x hx i => h.unit x hx _) ?_
    intro x hx i
    obtain ⟨y,hy⟩ := h.apply hx (b := work i) (by simp)
    rw [comp_apply,hy,Table.eqn,hz x hx,h.ready_all hp hz 0 x hx,hi x hx,ht x hx]
  exact ⟨he,fun x hx i => (congrFun (he x hx) (U.P.out i)).trans (h₀ i)⟩

end Flow
end Competing.Calendar.Logic
