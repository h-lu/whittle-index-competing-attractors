module
public import Solutions.Birth.Physical

/-! An explicit half-period and Sidon slots. There is a consecutive
interval of spare lags for balancing every edge and one further
residue outside the difference set for the one-date pulse. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset
namespace Competing.Calendar
variable {n : ℕ}

abbrev Label (n : ℕ) := Fin (n+1)

def slot (i : Label n) := i.val + (2*n+1)*i.val^2
def last (n : ℕ) := slot (Fin.last n)
def reserves (n : ℕ) := 2*n*n+2
def half (n : ℕ) := 2*last n + reserves n + 2
def period (n : ℕ) := 2*half n
def memory (n : ℕ) := 2000*period n - 1
def spare (i : Fin (reserves n)) := last n + i.val + 1
def pulse (n : ℕ) := last n + reserves n + 1

@[simp] theorem slot_zero (n : ℕ) : slot (0 : Label n) = 0 := by simp [slot]
theorem half_pos (n : ℕ) : 0 < half n := by unfold half;omega
theorem length_pos (n : ℕ) : 0 < period n := by unfold period; exact Nat.mul_pos (by decide) (half_pos n)
theorem memory_eq (n : ℕ) : memory n + 1 = 2000*period n := by
  have := length_pos n
  unfold memory;omega

theorem increasing (n : ℕ) : StrictMono (slot (n := n)) := by
  intro i j h
  exact Nat.add_lt_add_of_lt_of_le h (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h.le _))

theorem slot_bound (i : Label n) : slot i ≤ last n :=
  (increasing n).monotone (Fin.le_last i)

theorem slot_lt (i : Label n) : slot i < half n := by
  unfold half;have := slot_bound i;omega

theorem slot_pos (i : Fin n) : 0 < slot i.succ :=
  (slot_zero n).symm.trans_lt (increasing n (Fin.succ_pos i))

theorem sum_dim (i j : Label n) : slot i+slot j < half n := by
  unfold half;have := slot_bound i;have := slot_bound j;omega

theorem sidon {i j k l : Label n} (h : slot i+slot j ≡ slot k+slot l [MOD half n]) :
    (i = k ∧ j = l) ∨ (i = l ∧ j = k) := by
  have he := h.eq_of_lt_of_lt (sum_dim i j) (sum_dim k l)
  have eq (a b : Label n) :
      slot a + slot b = a.val + b.val + (2*n+1)*(a.val^2 + b.val^2) := by unfold slot;ring
  rw [eq,eq] at he
  have hs := congrArg (· % (2*n+1)) he
  simp only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt
    (show i.val+j.val < 2*n+1 by omega),Nat.mod_eq_of_lt (show k.val+l.val < 2*n+1 by omega)] at hs
  rw [hs] at he
  have hh := Nat.mul_left_cancel (by omega : 0 < 2*n+1) (Nat.add_left_cancel he)
  have ha : (i.val:ℤ) + j.val = k.val + (l.val:ℤ) := by exact_mod_cast hs
  have hb : (i.val:ℤ)^2 + (j.val:ℤ)^2 = (k.val:ℤ)^2 + (l.val:ℤ)^2 := by exact_mod_cast hh
  have hz : ((i.val:ℤ)-k.val)*(i.val-l.val) = 0 := by
    have hv : 2 * (((i.val:ℤ)-k.val)*(i.val-l.val)) = 0 := by
      linear_combination ha * ((i.val:ℤ)-j.val-k.val-l.val) + hb
    linarith
  simp only [Fin.ext_iff]
  rcases mul_eq_zero.mp hz with h|h
  · exact Or.inl ⟨by omega,by omega⟩
  exact Or.inr ⟨by omega,by omega⟩

def blank (n r : ℕ) : Prop := last n < r ∧ r+last n < half n

theorem spare_blank (i : Fin (reserves n)) : blank n (spare i) := by
  simp only [blank,spare,half]
  omega

theorem pulse_blank (n : ℕ) : blank n (pulse n) := by
  simp only [blank,pulse,half]
  omega

theorem blank.excludes {r : ℕ} (h : blank n r) (i j : Label n) :
    ¬ (slot i + r ≡ slot j [MOD half n]) := by
  intro he
  have hi := slot_bound i
  have hj := slot_bound j
  have hv := he.eq_of_lt_of_lt (by linarith [h.2]) (slot_lt j)
  linarith [h.1]

theorem blank.range {r : ℕ} (h : blank n r) : 0 < r ∧ r < half n :=
  ⟨lt_of_le_of_lt (Nat.zero_le _) h.1,lt_of_le_of_lt (Nat.le_add_right ..) h.2⟩

theorem pulse_avoids (n : ℕ) (i j : Label n) :
    ¬ (slot i + pulse n ≡ slot j [MOD half n]) := (pulse_blank n).excludes i j

end Competing.Calendar
