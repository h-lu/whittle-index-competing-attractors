module
public import Solutions.Chance.Tilt

/-! A two-atom shift. Its probability cost is quadratic even away from a fair coin. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Function
open scoped Classical
namespace Competing
namespace Chance
variable {X Y Z I J : Type}

variable {μ : Chance X} {u v : X} {c r : ℝ}

def score (μ : Chance X) (u x : X) := (if x = u then 1 else 0) / μ.pm u

theorem score_eval (hu : 0 < μ.pm u) (f : X → ℝ) :
    μ.E (fun x => score μ u x * f x) = f u := by
  have hh (x) : score μ u x * f x = (if x = u then (1:ℝ) else 0) * (f u / μ.pm u) := by
    by_cases hx : x = u <;> simp [score,hx,div_eq_mul_inv,mul_comm]
  simp only [hh,μ.right]
  change μ.pm u * _ = _
  field_simp

structure Pair (μ : Chance X) (u v : X) (c : ℝ) : Prop where
  pos : 0 < c
  first : c ≤ μ.pm u
  second : c ≤ μ.pm v

namespace Pair
variable (h : Pair μ u v c)
include h

theorem score_le (x) : |score μ u x - score μ v x| ≤ 1/c := by
  have hs (j) (hj : c ≤ μ.pm j) : score μ j x ∈ Set.Icc (0:ℝ) (1/c) := by
    unfold score
    split
    · exact ⟨div_nonneg zero_le_one (h.pos.le.trans hj),one_div_le_one_div_of_le h.pos hj⟩
    rw [zero_div];exact ⟨le_rfl,one_div_nonneg.mpr h.pos.le⟩
  have hi := hs _ h.first;have hj := hs _ h.second
  rw [abs_le]
  constructor <;> linarith [hi.1,hi.2,hj.1,hj.2]

theorem eval (f : X → ℝ) :
    μ.E (fun x => (1+r*(score μ u x - score μ v x)) * f x) =
      μ.E f + r*(f u - f v) := by
  simp only [add_mul,one_mul,mul_assoc,sub_mul,μ.add,μ.mul,μ.sub,
    score_eval (h.pos.trans_le h.first),score_eval (h.pos.trans_le h.second)]

def shift (h : Pair μ u v c) (hr : |r| ≤ c) : Density μ where
  w x := 1+r*(score μ u x - score μ v x)
  pos x := by
    have hl := mul_le_mul hr (h.score_le x) (abs_nonneg _) h.pos.le
    rw [← abs_mul,mul_one_div,div_self h.pos.ne'] at hl
    linarith [(abs_le.mp hl).1]
  total := by simpa using h.eval (r := r) (fun _ => 1)

theorem expectation (hr : |r| ≤ c) (f) :
    (h.shift hr).law.E f = μ.E f + r*(f u - f v) := h.eval f

theorem square (hr : |r| ≤ c) :
    μ.E (fun x => (h.shift hr).w x ^ 2) ≤ 1+2/c*r^2 := by
  simp only [sq]
  rw [← Density.eval,h.expectation,Density.total]
  have hh := (abs_le.mp (h.score_le u)).2
  have hl := (abs_le.mp (h.score_le v)).1
  dsimp only [shift]
  nlinarith [mul_le_mul_of_nonneg_right (show
    score μ u u - score μ v u - (score μ u v - score μ v v) ≤ 2/c by rw [← mul_one_div];linarith)
    (sq_nonneg r)]
end Pair

end Chance
end Competing
