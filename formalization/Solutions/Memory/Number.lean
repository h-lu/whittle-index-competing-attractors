module
public import Solutions.Pricing.Prefix

/-! Number a finite state space in increasing order of the prescribed blocks.
Within a tie use a single fixed enumeration. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Function
open scoped Classical
namespace Competing.Memory
variable {X : Type} [Fintype X] (key : X → ℕ)

def label (x : X) : ℕ := key x * Fintype.card X + (Fintype.equivFin X x).val

theorem label_lt {x y : X} (h : key x < key y) : label key x < label key y := by
  unfold label
  have hx := (Fintype.equivFin X x).isLt
  have hu := Nat.mul_le_mul_right (Fintype.card X) (show key x + 1 ≤ key y from h)
  rw [add_mul,one_mul] at hu
  omega

theorem label_injective : Injective (label key) := by
  intro x y he
  rcases lt_trichotomy (key x) (key y) with h|h|h
  · exact ((label_lt key h).ne he).elim
  · unfold label at he
    rw [h] at he
    exact (Fintype.equivFin X).injective (Fin.ext (Nat.add_left_cancel he))
  exact ((label_lt key h).ne he.symm).elim

def earlier (x : X) := univ.filter fun y => label key y < label key x

theorem in_earlier (x y : X) : y ∈ earlier key x ↔ label key y < label key x := by
  simp [earlier]

def ix (x : X) : Fin (Fintype.card X) :=
  ⟨(earlier key x).card,card_lt_card (show earlier key x ⊂ univ from
    ⟨subset_univ _,fun h => (lt_irrefl _ ((in_earlier ..).mp (h (mem_univ _))))⟩)⟩

theorem ix_lt {x y : X} (h : label key x < label key y) : ix key x < ix key y := by
  apply card_lt_card (s := earlier key x) (t := earlier key y)
  refine ⟨fun i hi => (in_earlier ..).mpr (((in_earlier ..).mp hi).trans h),fun hu => ?_⟩
  exact lt_irrefl _ ((in_earlier ..).mp (hu ((in_earlier ..).mpr h)))

def number : X ≃ State (Fintype.card X) :=
  Equiv.ofBijective (ix key) ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨by
      intro x y h
      rcases lt_trichotomy (label key x) (label key y) with hl|he|hg
      · exact ((ix_lt key hl).ne h).elim
      · exact label_injective key he
      exact ((ix_lt key hg).ne h.symm).elim,
    (Fintype.card_fin _).symm⟩)

theorem order {x y : X} (h : key x < key y) : number key x < number key y :=
  ix_lt key (label_lt key h)

theorem weak_order {x y : X} (h : number key x ≤ number key y) : key x ≤ key y :=
  le_of_not_gt (fun hu => (order key hu).not_ge h)

theorem consecutive {x y : X} (h : key y = key x + 1)
    (hx : ∀ z, key z = key x → z = x) (hy : ∀ z, key z = key y → z = y) :
    (number key y).val = (number key x).val + 1 := by
  have hh := Fin.lt_def.mp (order key (show key x < key y by omega))
  by_contra he
  let i : State (Fintype.card X) := ⟨(number key x).val+1,by have := (number key y).isLt;omega⟩
  obtain ⟨z,hz⟩ := (number key).surjective i
  have hxz : number key x < number key z := by rw [hz];exact Nat.lt_succ_self _
  have hzy : number key z < number key y := by rw [hz];change (number key x).val+1 < _;omega
  have h1 := (weak_order key hxz.le).lt_of_ne fun h' => hxz.ne (congrArg _ (hx z h'.symm).symm)
  have h2 := (weak_order key hzy.le).lt_of_ne fun h' => hzy.ne (congrArg _ (hy z h'))
  omega

end Competing.Memory
