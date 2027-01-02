module
public import Solutions.Design.Tolerance

/-! Rational parameters for a physical list. The order on the
physical gates is the order from the top down in D. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset
namespace Competing.Calendar
variable {n : ℕ} {δ w : ℚ}

def gap (n : ℕ) := 1/(4*((n:ℚ)+1))
def level (i : Fin n) := 33/4 + ((n:ℚ)-i.val)*gap n

theorem gap_pos (n : ℕ) : 0 < gap n := by unfold gap;positivity

theorem gap_sum (n : ℕ) : ((n:ℚ)+1)*gap n = 1/4 := by unfold gap;field_simp

theorem gap_max (n) : gap n ≤ 1/4 := by
  linarith [gap_sum n,mul_nonneg (Nat.cast_nonneg (α := ℚ) n) (gap_pos n).le]

theorem level_bounds (i : Fin n) : level i ∈ Set.Ioo (33/4:ℚ) (17/2) := by
  have hp := gap_pos n
  have hi : (i.val:ℚ) < n := by exact_mod_cast i.isLt
  unfold level
  constructor
  · linarith [mul_pos (sub_pos.mpr hi) hp]
  linarith [gap_sum n,mul_nonneg (Nat.cast_nonneg (α := ℚ) i.val) hp.le]

theorem level_gap {i j : Fin n} (h : i < j) : level j + gap n ≤ level i := by
  have ht : (i.val:ℚ)+1 ≤ j.val := by exact_mod_cast (show i.val+1 ≤ j.val from h)
  unfold level;linarith [mul_le_mul_of_nonneg_right ht (gap_pos n).le]

structure Layout (n : ℕ) where
  W : Network n
  input : Fin n → Bool
  ext : Fin n → Bool
  cost : Fin n → ℚ

namespace Layout
variable (P : Layout n)

structure Valid : Prop where
  wire : P.W.Valid
  spread : ∀ i, P.input i = true → P.W.amount i < 99/800
  marker : ∀ i d, 0 ≤ P.W i (0,d)
  cross : ∀ i j, 0 ≤ P.W i (j,true)

def board (w δ : ℚ) : Board n := ⟨⟨δ,w,level,P.ext⟩,P.W,P.input,P.cost⟩

def scale := 2*star n + 100 + ∑ i, |P.cost i|

def cap := min (gap n / (5*P.scale)) (tolerance n / (4*(star n+1)))

def segment (w : ℚ) := P.scale * w

theorem scale_ge : 2*star n + 100 ≤ P.scale := le_add_of_nonneg_right
  (sum_nonneg fun _ _ => abs_nonneg _)

theorem cost_le (i) : 2*star n + 100 + |P.cost i| ≤ P.scale :=
  add_le_add le_rfl (single_le_sum (f := fun j => |P.cost j|) (fun _ _ => abs_nonneg _) (mem_univ i))

theorem scale_pos : 0 < P.scale := by linarith [P.scale_ge,star_nonneg n]

theorem cap_pos : 0 < P.cap := by
  have := P.scale_pos
  have := star_nonneg n
  exact lt_min (div_pos (gap_pos n) (by positivity)) (div_pos (tolerance_pos n) (by positivity))

structure Room (w δ : ℚ) : Prop where
  pos : 0 < w
  thin : w < P.cap
  delta : 0 < δ
  small : δ < 1/10000
  rate : δ < w/20

namespace Room
variable {P}
variable (h : P.Room w δ)
include h

theorem separation : 5 * P.segment w < gap n := by
  unfold segment
  have hp := P.scale_pos
  have hl := (lt_div_iff₀ (by positivity)).mp (lt_min_iff.mp h.thin).1
  linarith

theorem modest : star n * w < tolerance n / 4 := by
  have hp := star_nonneg n
  have hl := (lt_div_iff₀ (by positivity)).mp (lt_min_iff.mp h.thin).2
  linarith [h.pos]

theorem width : 100*w ≤ P.segment w :=
  mul_le_mul_of_nonneg_right (by linarith [P.scale_ge,star_nonneg n]) h.pos.le

theorem tiny : w < 1/1000 := by
  linarith [h.width,h.separation,gap_max n]

theorem start (i) :
    |(P.board w δ).start i - level i| + 2*w ≤ P.segment w := by
  have hm := mul_le_mul_of_nonneg_right (P.cost_le i) h.pos.le
  have hs := mul_nonneg (star_nonneg n) h.pos.le
  have hv := mul_le_mul_of_nonneg_left (le_abs_self (P.cost i)) h.pos.le
  have hl := mul_le_mul_of_nonneg_left (neg_le_abs (P.cost i)) h.pos.le
  have hz := mul_nonneg (abs_nonneg (P.cost i)) h.pos.le
  change |δ + level i + w * ((if P.input i then 0 else P.cost i) - 1/2) - level i| + 2*w ≤ P.scale*w
  rw [← le_sub_iff_add_le,abs_le]
  split_ifs <;> constructor <;> linarith [h.rate,h.delta,h.pos]

theorem heights (i : Label n) : 81/10 ≤ (P.board w δ).height i := by
  cases i using Fin.cases with
  | zero => norm_num [Board.height]
  | succ i =>
    rw [Board.height,Fin.cases_succ]
    linarith [(level_bounds i).1,h.start i,neg_le_abs ((P.board w δ).start i - level i),
      h.separation,gap_max n,h.pos]

theorem spacing (i : Fin n) :
    (P.board w δ).start i + w < (P.board w δ).height i.castSucc := by
  have h1 := le_abs_self ((P.board w δ).start i - level i)
  generalize hi : i.castSucc = j
  cases j using Fin.cases with
  | zero =>
    rw [Board.height,Fin.cases_zero]
    linarith [h.start i,(level_bounds i).2,h.separation,gap_max n,h.pos]
  | succ j =>
    have hj : j < i := by simp only [Fin.ext_iff,Fin.val_succ,Fin.val_castSucc] at hi;omega
    rw [Board.height,Fin.cases_succ]
    linarith [h.start i,h.start j,level_gap hj,h.separation,h.pos,h.width,
      neg_le_abs ((P.board w δ).start j - level j)]

theorem ready (hv : P.Valid) : (P.board w δ).Valid := by
  exact ⟨⟨h.delta,h.small,h.pos,by change w < 1;linarith [h.tiny],
    fun i => ⟨(level_bounds i).1,by change level i < _;linarith [(level_bounds i).2]⟩⟩,
    hv.wire,hv.spread,by linarith [h.heights (Fin.last n)],h.spacing⟩

theorem safe (hv : P.Valid) : (P.board w δ).Safe :=
  ⟨h.heights _,hv.marker,hv.cross⟩

end Room
end Layout
end Competing.Calendar
