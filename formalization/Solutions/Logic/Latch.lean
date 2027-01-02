module
public import Solutions.Logic.Compare

/-! Each remaining feedback loop is a scalar clipped affine map
with slope greater than one. Record the choice of its fixed point. -/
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

def digit (b : Bool) : ℝ := if b then 1 else 0
def triple (r : ℝ) : Option Bool → ℝ
  | none => r
  | some b => digit b

theorem Bit.choose {b} (h : Bit b) : ∃ a, digit a = b := by
  rcases h with rfl|rfl
  · exact ⟨false,by simp [digit]⟩
  exact ⟨true,rfl⟩

theorem triple_mem {b r : ℝ} (h : b = 0 ∨ b = r ∨ b = 1) :
    ∃ a, triple r a = b := by
  rcases h with rfl|rfl|rfl
  · exact ⟨some false,by simp [triple,digit]⟩
  · exact ⟨none,rfl⟩
  exact ⟨some true,rfl⟩

def latBase (U : Table Y) (p b : ℝ) (i : Bool) :=
  10*(active p-1) - (if i then 0 else 2*(U.S:ℝ)*b)
def latVal (U : Table Y) (p b : ℝ) (i : Bool) :=
  triple (-latBase U p b i / ((U.S:ℝ)-1))
def alarmVal (l : ℝ) := triple (-(16*l-8)/(16-1))

namespace Flow
variable (h : Flow U m f S z)
include h

theorem latches {p b c} (hg : U.Gains) (hr : ∀ x ∈ S, Rest (z x) p b c) (i) :
    ∃ j, ∀ x ∈ S, z x (latch i) = latVal U p b i j := by
  have he (x) (hx : x ∈ S) :
      z (f x) (latch i) = read (U.S*z x (latch i) + latBase U p b i) := by
    have hh := hr x hx
    obtain ⟨y,hy⟩ := h.apply hx (b := latch i) (by simp)
    rw [hy,Table.eqn,delta,hh.carried,hh.carried,hh.start,hh.offsets,hh.silence,latBase]
    congr 1
    ring
  obtain ⟨v,hv,_,hz⟩ := fixed_scalar h.H (h.cont (latch i))
    (by linarith [hg.lock]) he
  obtain ⟨j,hj⟩ := triple_mem hv
  exact ⟨j,fun x hx => (hz x hx).trans hj.symm⟩

theorem alarm_state {l} (hl : ∀ x ∈ S, z x (latch false) = l)
    (hr : ∀ x ∈ S, z x conflict = 0) :
    ∃ j, ∀ x ∈ S, z x alarm = alarmVal l j := by
  have he (x) (hx : x ∈ S) : z (f x) alarm = read (16*z x alarm + (16*l-8)) := by
    obtain ⟨y,hy⟩ := h.apply hx (b := alarm) (by simp)
    rw [hy,Table.eqn,hl x hx,hr x hx,mul_zero,add_zero,add_sub_assoc]
  obtain ⟨v,hv,_,hz⟩ := fixed_scalar h.H (h.cont alarm) (by norm_num) he
  obtain ⟨j,hj⟩ := triple_mem hv
  exact ⟨j,fun x hx => (hz x hx).trans hj.symm⟩

theorem tape_state {p b r}
    (hz : ∀ x ∈ S, z x power = p) (ht : ∀ x ∈ S, z x mute = b)
    (hi : ∀ x ∈ S, z x input = r) :
    ∀ x ∈ S, z x tape = read (p/2 - r + p - 1 - 20*b) := by
  refine h.force (by simp) fun x hx y => ?_
  rw [Table.eqn,hz x hx,ht x hx,hi x hx]

end Flow
end Competing.Calendar.Logic
