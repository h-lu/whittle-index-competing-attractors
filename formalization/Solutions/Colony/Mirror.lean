module
public import Solutions.Colony.Film
public import Solutions.Chance.Link

/-! Single-label reflection. The C types are deliberately allowed to
change under relabelling. A D reset is paired to the spare and conversely. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Function
open scoped Classical
namespace Competing

open Memory Memory.Node
namespace Colony
variable {m p N K L t u : ℕ}

open Mass
inductive Mirror (R : ℕ → Prop) (t : ℕ) : Node m p → Node m p → Prop
  | c {i j} (hi : ref i = false) (hj : ref j = false) : Mirror R t (ctrl i) (ctrl j)
  | d {i} (hi : ref i = true) : Mirror R t (ctrl i) spare
  | low {i} (hi : ref i = true) : Mirror R t spare (ctrl i)
  | free (b : Bool) : Mirror R t (pool b) (pool (!b))
  | words (a b : Bool) (u v : Word p) (k : Age p)
      (h : ∀ l, watched R t k l → v l = !(u l)) : Mirror R t (slot a u k) (slot b v k)

variable {R : ℕ → Prop} {x y : Node m p}

namespace Mirror
theorem other (z : Node m p) (h : common z) : Mirror R t z (Memory.flip z) := by
  cases z with
  | pool b => exact free b
  | slot a w k => exact words _ _ _ _ _ (fun _ _ => rfl)
  | _ => exact (show False from h).elim

theorem both (h : Mirror R t x y) : lane x ↔ lane y := by
  cases h with
  | c hi hj => rw [lane_ctrl,lane_ctrl,hi,hj]
  | d hi | low hi => simp [lane_ctrl,hi,show ¬lane (spare : Node m p) by simp [lane_iff]]
  | _ => simp [lane_iff]

theorem opposite (h : Mirror R t x y) (ht : R t) (hx : ¬lane x) :
    above y = !(above x) := by
  cases h with
  | c hi _ => exact (hx ((lane_ctrl _).mpr hi)).elim
  | d hi | low hi => simp [above,hi]
  | free b => rfl
  | words _ _ _ _ k hv => exact hv k ⟨le_rfl,by simpa using ht⟩

theorem sides (h : Mirror R t x y) (ht : R t) :
    above y = true ↔ above x = false ∧ ¬lane x := by
  by_cases hx : lane x
  · have hy := h.both.mp hx
    have hn : above y ≠ true := fun he => hy.1.not_ge ((above_iff _).mp he)
    simp [hn,hx]
  simp [h.opposite ht hx,hx]

variable {f g : Node m p → ℚ}
theorem uniform (h : ∀ x y, Mirror R t x y → f x = g y) :
    Memory.uniform m p f = Memory.uniform m p g := by
  rw [← uniform_symm g,← basis,← basis (Memory.uniform m p) (g ∘ Memory.flip)]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : common i
  · rw [h _ _ (other i hi)];rfl
  simp [uniform_coeff,hi]

theorem restore {A : Hardware m p} (ha : A.Legal)
    (h : ∀ x y, Mirror R t x y → f x = g y) : A.reset f = A.reset g := by
  have hc (i : Ctrl m) :
      A.width i * f (ctrl i) - A.width i * g (ctrl i) =
        (A.width i - if ref i then 0 else A.width i) * (g spare - f spare) := by
    cases hi : ref i
    · rw [h _ _ (c hi hi)];simp
    rw [h _ _ (d hi),← h _ _ (low hi)];simp;ring
  have hd := congrArg (fun w : Ctrl m → ℚ => ∑ i, w i) (funext hc)
  rw [sum_sub_distrib,← sum_mul,sum_sub_distrib,ha.total,ha.low_width] at hd
  have hf : f Memory.first = g mate := h _ _ (other _ trivial)
  have hg : f mate = g Memory.first := h _ _ (other _ trivial)
  rw [Hardware.reset_apply,Hardware.reset_apply,hf,hg,uniform h]
  congr 1;linarith

theorem free_test (h : ∀ x y, Mirror R t x y → f x = g y) :
    Memory.coin m p f = Memory.coin m p g := by
  rw [coin_apply,coin_apply,h _ _ (free true),h _ _ (free false),add_comm];rfl

end Mirror

end Colony
end Competing
