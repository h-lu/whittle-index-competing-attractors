module
public import Solutions.Logic.Scalar

/-! The power value is constant. The readiness chain is digital
even at the intermediate power fixed point. -/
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

def Bit (b : ℝ) := b = 0 ∨ b = 1
def Power (p : ℝ) := p = 0 ∨ p = 1/7 ∨ p = 1
def boost (m : ℝ) := read (12*g₂ m - 9)
def active (p : ℝ) := read (4*p-2)

theorem Bit.unit {b} (h : Bit b) : b ∈ Set.Icc (0:ℝ) 1 := by rcases h with rfl|rfl <;> simp
theorem Power.unit {p} (h : Power p) : p ∈ Set.Icc (0:ℝ) 1 := by
  rcases h with rfl|rfl|rfl <;> norm_num
theorem Power.small {p} (h : Power p) (hp : p ≠ 1) : p ≤ 1/7 := by
  rcases h with rfl|rfl|rfl <;> first | contradiction | norm_num
theorem Power.bit {p} (h : Power p) : Bit (active p) := by
  rcases h with rfl|rfl|rfl <;> norm_num [Bit,active,read,Memory.clip]
theorem Power.again {p} (h : Power p) : active (active p) = active p := by
  rcases h.bit with hh|hh <;> rw [hh] <;> norm_num [active,read,Memory.clip]
theorem Power.off {p} (h : Power p) (hp : p ≠ 1) : active p = 0 :=
  read_zero (by linarith [h.small hp])
theorem active_one : active 1 = 1 := read_one (by norm_num)
theorem boost_one : boost 1 = 1 := by
  rw [boost, show g₂ 1 = 1 from read_one (by norm_num)]
  exact read_one (by norm_num)

theorem boost_zero (hm : m ≤ 1/2) : boost m = 0 := by
  have h : g₂ m ≤ 3/8 := (read_mono (by linarith : (5*m-1)/4 ≤ 3/8)).trans_eq
    (read_of_mem (by norm_num))
  exact read_zero (by linarith)

namespace Flow
variable (h : Flow U m f S z)
include h

theorem external : ∀ x ∈ S, z x outside = boost m :=
  h.force (by simp) fun _ _ _ => rfl

theorem level (hm : m ≤ 1/2 ∨ m = 1) :
    ∃ p, Power p ∧ (m = 1 → p = 1) ∧ ∀ x ∈ S, z x power = p := by
  have he (x) (hx : x ∈ S) :
      z (f x) power = read (8*z x power + (2*boost m-1)) := by
    obtain ⟨y,hy⟩ := h.apply hx (b := power) (by simp)
    rw [hy,Table.eqn,h.external x hx,add_sub_assoc]
  obtain ⟨p,hp,hp',hz⟩ := fixed_scalar h.H (h.cont power) (by norm_num) he
  rcases hm with hm|rfl
  · rw [boost_zero hm] at hp
    refine ⟨p,?_,by intro he;linarith,hz⟩
    unfold Power
    norm_num at hp
    exact hp
  obtain ⟨x,hx⟩ := h.H.nonempty
  have hn := h.nonneg hx power
  rw [hz x hx] at hn
  rw [boost_one,read_one (by linarith)] at hp'
  exact ⟨1,Or.inr (Or.inr rfl),fun _ => rfl,fun x hx => (hz x hx).trans hp'.symm⟩

theorem ready_all {p} (hp : Power p) (hz : ∀ x ∈ S, z x power = p) (i : Fin 20) :
    ∀ x ∈ S, z x (ready i) = active p := by
  induction i using Fin.induction with
  | zero =>
    refine h.force (by simp) fun x hx y => ?_
    rw [Table.eqn,show (Table.earlier 0 : Gate Y) = power by simp [Table.earlier],hz x hx];rfl
  | succ i ih =>
    refine h.force (by simp) fun x hx y => ?_
    have hi : (Table.earlier i.succ : Gate Y) = ready i.castSucc := by
      simp [Table.earlier];rfl
    rw [Table.eqn,hi,ih x hx]
    exact hp.again

theorem clear_alarm (x) (hx : x ∈ S) :
    z x (latch false) < 6/10 ∧ z x conflict < 6/10 := by
  have hl := h.limit _ (h.H.maps hx)
  obtain ⟨y,hy⟩ := h.apply hx (b := alarm) (by simp)
  rw [hy,Table.eqn] at hl
  have hu {r} (hr : read r < 6/10) : r < 1 :=
    lt_of_not_ge fun h => by rw [read_one h] at hr;norm_num at hr
  constructor <;> linarith [hu hl,h.nonneg hx alarm,h.nonneg hx (latch false),h.nonneg hx conflict]

end Flow
end Competing.Calendar.Logic
