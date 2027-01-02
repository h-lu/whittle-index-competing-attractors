module
public import Solutions.Route.Equations

/-! Remove just the compensating copy average, retaining any true
use of the budget coordinate (in particular its use by the reader).
This is an identity on arbitrary, possibly unequal, copy values. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset
open scoped Classical
namespace Competing.Calendar.Circuit
variable {X : Type} [Fintype X] (C : Circuit X)

def intended (x y : X) :=
  C.coef x y false + (if x = C.inp ∧ y ≠ C.inp then 1 else 0)

def net (x y : Fin C.n → ℝ) (i : Fin C.n) :=
  (∑ g, (C.intended g (C.group i):ℝ) * C.feed x g i) +
    C.send y i true - C.cost (C.group i)

theorem cancel (x y) (i) (hi : C.group i ≠ C.inp) :
    C.send x i false + C.send y i true - C.cost (C.group i) =
      C.net x y i - C.avg x C.inp := by
  have he (g) : (C.intended g (C.group i):ℝ) * C.feed x g i =
      C.coef g (C.group i) false * C.feed x g i +
      (if g = C.inp then C.feed x g i else 0) := by
    rw [intended,Rat.cast_add,add_mul]
    by_cases hg : g = C.inp <;> simp [hi,hg]
  rw [net]
  simp only [he,sum_add_distrib,sum_ite_eq',mem_univ,ite_true]
  rw [C.feed_ne _ hi,C.signal,weighted];ring

variable {C} {w δ : ℚ} {t : ℕ} {v y : ℕ → ℝ} {i : Fin C.n}

theorem preclip (hv : (C.layout.board w δ).Valid)
    (hs : (C.layout.board w δ).Safe) (hi : C.group i ≠ C.inp)
    (ha : Active i.succ v t) (hr : Slots i.succ y t) (β : ℝ) :
    let B := C.layout.board w δ
    let x := takeAt (B.gates y) t i.succ false
    let x' := takeAt (B.gates y) t i.succ true
    B.raw i (y t) = C.net x x' i + B.extInput i v t +
      B.shift i v t (B.residual β v y t) + 1/2 - β/w - C.avg x C.inp := by
  dsimp only
  have h1 : (C.layout.board w δ).input i = false := decide_eq_false hi
  have h2 : (C.layout.board w δ).cost i = C.cost (C.group i) := rfl
  have h3 : (C.layout.board w δ).lam = w := rfl
  rw [Board.preclip hv hs ha hr β,C.slot_sum,h1,ite_eq_right (by decide),h2,C.cancel _ _ _ hi,h3]
  ring

theorem avg_bound {x : Fin C.n → ℝ} {g} {z e : ℝ}
    (hx : ∀ i, C.group i = g → |x i-z| ≤ e) : |C.avg x g - z| ≤ e := by
  have hp : 0 < (C.number g:ℝ) := by exact_mod_cast C.positive g
  have he : C.avg x g - z = (∑ i ∈ C.pool g, (x i-z)) / C.number g := by
    rw [avg,sum_sub_distrib,sum_const,C.pool_size,nsmul_eq_mul,sub_div,
      mul_div_cancel_left₀ _ hp.ne']
  rw [he,abs_div,abs_of_pos hp,div_le_iff₀ hp,mul_comm]
  have hh := sum_le_sum (s := C.pool g) fun i hi => hx _ (C.mem_pool.mp hi)
  rw [sum_const,pool_size,nsmul_eq_mul] at hh
  exact (abs_sum_le_sum_abs _ _).trans hh

theorem tracking {x : Fin C.n → ℝ} {z e : ℝ} (hz : z ∈ Set.Icc (0:ℝ) 1)
    (hx : ∀ i, C.group i = C.inp → ∃ d, |d| ≤ e ∧ x i = read (z+d)) :
    |C.avg x C.inp - z| ≤ e := by
  refine avg_bound fun i hi => ?_
  obtain ⟨d,hd,he⟩ := hx i hi
  have hh := read_lip (z+d) z
  rw [read_of_mem hz,add_sub_cancel_left] at hh
  rw [he];exact hh.trans hd

theorem nominal {x : Fin C.n → ℝ} {z e t : ℝ} (hz : z ∈ Set.Icc (0:ℝ) 1)
    (hx : ∀ i, C.group i = C.inp → ∃ d, |d| ≤ e ∧ x i = read (z+d)) (ht : |t| ≤ e) :
    |t + z - C.avg x C.inp| ≤ 2*e := by
  have hh := abs_sub_le_iff.mp (tracking hz hx)
  rw [abs_le]
  constructor <;> linarith [(abs_le.mp ht).1,(abs_le.mp ht).2]

end Competing.Calendar.Circuit
