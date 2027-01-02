module
public import Solutions.Design.Family

/-! A finite rational circuit before copying. The two coefficient
arrays are indexed by sender, receiver, and lag type, and include
the compensation term from the budget group. The marker return
is added separately. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset
open scoped Classical
namespace Competing.Calendar
variable {X : Type} [Fintype X]

structure Circuit (X : Type) where
  inp : X
  tape : X
  fire : X
  ext : X → Bool
  cost : X → ℚ
  coef : X → X → Bool → ℚ

namespace Circuit
variable (C : Circuit X)

structure Valid : Prop where
  source : C.inp ≠ C.fire
  reader : C.tape ≠ C.inp
  terminal : ∀ x b, C.coef C.fire x b = 0
  noInput : ∀ x b, C.coef x C.inp b = 0
  budget : ∀ x b, |C.coef C.inp x b| ≤ 2
  cross : ∀ x y, 0 ≤ C.coef x y true

def sizeCoeff := ∑ x, ∑ y, ∑ b, |C.coef x y b|
def copies := 101 + ⌈8*C.sizeCoeff⌉₊
def supply := Fintype.card X * C.copies
def abundance := 50 * (C.supply + 1)
def number (x : X) :=
  if x = C.inp then C.abundance else if x = C.fire then 1 else C.copies

abbrev Physical := (x : X) × Fin (C.number x)
def n := Fintype.card C.Physical

theorem large : 101 ≤ C.copies := Nat.le_add_right ..
theorem positive (x) : 0 < C.number x := by
  have := C.large
  unfold number abundance
  split_ifs <;> omega

theorem enough (x y b) : 4*|C.coef x y b| + 1 < (C.copies:ℚ) := by
  have hm : |C.coef x y b| ≤ C.sizeCoeff :=
    (single_le_sum (f := fun z => |C.coef x y z|) (fun _ _ => abs_nonneg _) (mem_univ b)).trans
      ((single_le_sum (f := fun j => ∑ z, |C.coef x j z|)
        (fun _ _ => sum_nonneg fun _ _ => abs_nonneg _) (mem_univ y)).trans
        (single_le_sum (f := fun i => ∑ j, ∑ z, |C.coef i j z|)
          (fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _) (mem_univ x)))
  rw [copies];push_cast
  linarith [Nat.le_ceil (8*C.sizeCoeff),abs_nonneg (C.coef x y b)]

def origin (x : X) : C.Physical := ⟨x,⟨0,C.positive x⟩⟩

theorem size_pos : 0 < C.n := Fintype.card_pos_iff.mpr ⟨C.origin C.inp⟩

def lowest : Fin C.n := ⟨C.n - 1,by have := C.size_pos;omega⟩

def assign : Fin C.n ≃ C.Physical :=
  let e := (Fintype.equivFin C.Physical).symm
  e.trans (Equiv.swap (e C.lowest) (C.origin C.inp))

def group (i : Fin C.n) := (C.assign i).1

def pool (x : X) := univ.filter (fun i => C.group i = x)

theorem bottom : C.group C.lowest = C.inp := by
  let e := (Fintype.equivFin C.Physical).symm
  exact congrArg (fun p : C.Physical => p.1) (Equiv.swap_apply_left (e C.lowest) (C.origin C.inp))

@[simp] theorem mem_pool {i x} : i ∈ C.pool x ↔ C.group i = x := by simp [pool]

theorem partition {M : Type*} [AddCommMonoid M] (f : Fin C.n → M) :
    ∑ i, f i = ∑ x, ∑ i ∈ C.pool x, f i := by
  simp only [pool,sum_filter]
  rw [sum_comm (s := univ (α := X))]
  simp

theorem reindex {M : Type*} [AddCommMonoid M] (f : Fin C.n → M) (x) :
    ∑ i ∈ C.pool x, f i = ∑ j, f (C.assign.symm ⟨x,j⟩) := by
  rw [pool,sum_filter,← C.assign.symm.sum_comp (fun i => if C.group i = x then f i else 0)]
  rw [Fintype.sum_sigma]
  simp only [group,Equiv.apply_symm_apply]
  rw [sum_eq_single x]
  · simp
  · intro y _ hy
    exact sum_eq_zero fun i _ => ite_eq_right hy
  simp

@[simp] theorem pool_size (x) : (C.pool x).card = C.number x := by
  simpa using C.reindex (fun _ => (1:ℕ)) x

@[simp] theorem input_count : C.number C.inp = C.abundance := by simp [number]

theorem other_count {x} (hx : x ≠ C.inp) : C.number x ≤ C.copies := by
  rw [number,ite_eq_right hx]
  split
  · have := C.large;omega
  exact le_rfl

theorem abundance_bound : 50 * C.copies < C.abundance := by
  have hh : 1 ≤ Fintype.card X := Fintype.card_pos_iff.mpr ⟨C.inp⟩
  have hs := Nat.mul_le_mul_right C.copies hh
  simp only [Nat.one_mul] at hs
  unfold abundance supply;omega

theorem excess : C.n ≤ C.abundance + C.supply := by
  have hx (x) : C.number x ≤ (if x = C.inp then C.abundance else 0) + C.copies := by
    split
    next he => rw [he,input_count];omega
    next he => rw [zero_add];exact C.other_count he
  have ht := sum_le_sum (s := univ) fun i _ => hx i
  rw [sum_add_distrib,sum_ite_eq',ite_eq_left (mem_univ _),sum_const,card_univ,smul_eq_mul] at ht
  simpa only [n,Physical,Fintype.card_sigma,Fintype.card_fin,supply] using ht

theorem remaining : (univ.filter fun i => C.group i ≠ C.inp).card ≤ C.supply := by
  have hh := card_filter_add_card_filter_not (s := univ) (fun i => C.group i = C.inp)
  rw [card_univ,Fintype.card_fin] at hh
  change (C.pool C.inp).card + _ = _ at hh
  rw [pool_size,input_count] at hh
  have := C.excess
  unfold Ne
  omega

end Circuit
end Competing.Calendar
