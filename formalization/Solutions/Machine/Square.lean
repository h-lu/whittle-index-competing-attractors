module
public import Solutions.Machine.Amplifier

/-! Bounded search by integer squaring replaces the irrational
endpoint by a downward-rounded dyadic at the current precision. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Function
namespace Competing.Calendar.Machine

variable {I J : Type} {p : Scale I} {a b : I → ℕ}
variable {X Y Z W : Type} [Reg X] [Reg Y] [Reg Z] [Reg W]
variable {x : I → X} {y : I → Y} {z : I → Z}
variable {u v : I → Analog}

theorem core_range : boundaryLimit ∈ Set.Ioo (7/10:ℝ) (3/4) := by
  constructor <;> nlinarith [limit_positive,limit_sq]

def root (n : ℕ) := ⌊boundaryLimit * n⌋₊
theorem root_le (n) : root n ≤ n := by
  have h := Nat.floor_le (mul_nonneg limit_positive.le (Nat.cast_nonneg (α := ℝ) n))
  exact_mod_cast h.trans (by nlinarith [core_range.2] : boundaryLimit*n ≤ (n:ℝ))

theorem root_test (m n : ℕ) :
    m ≤ root n ↔ 2*m*m ≤ n*n := by
  rw [root,Nat.le_floor_iff (by have := limit_positive;positivity)]
  have h₁ : 2*(boundaryLimit*n)*(boundaryLimit*n) = (n:ℝ)*n := by
    linear_combination ((n:ℝ)*n) * limit_sq
  have h₂ := mul_nonneg limit_positive.le (Nat.cast_nonneg (α := ℝ) n)
  have h₃ : 2*m*m ≤ n*n ↔ 2*(m:ℝ)*m ≤ (n:ℝ)*n := by norm_cast
  rw [h₃,← h₁]
  constructor <;> intro h <;> nlinarith [Nat.cast_nonneg (α := ℝ) m]

theorem Fast.root (ha : Fast p x a) (hs : Small p a) :
    Fast p x (fun i => Machine.root (a i)) := by
  let r := fun i k => min k (Machine.root (a i))
  refine (repeatSteps r ha hs ((nat 0).congr (fun _ => (Nat.zero_min _).symm)) ?_).congr
    (fun i => min_eq_right (root_le _))
  have hk : Fast (p.during a) (entry x r) (fun u => u.k+1) := index.inc
  have hb := hs.index.inc
  have ht := (hk.double hb).mul hk (hb.pack 2) hb
  have hh := ht.le (ha.mul ha hs hs).outer (hs.mul hs).outer
  refine (hh.branch hk previous).congr (fun u => ?_)
  simp only [r,decide_eq_true_eq,← root_test]
  split <;> omega

def approx (s) := pile (weight s) (root (2^s))
def endpoint (s e : ℕ) := remove (approx s) (weight (e+4))

theorem approx_bounds (s) :
    boundaryLimit - 1/(2:ℝ)^s < (approx s).val ∧ (approx s).val ≤ boundaryLimit := by
  have h := Nat.floor_le (mul_nonneg limit_positive.le
    (Nat.cast_nonneg (α := ℝ) (2^s)))
  have hl := Nat.lt_floor_add_one (boundaryLimit * ((2^s:ℕ):ℝ))
  change ((root (2^s)):ℝ) ≤ _ at h
  change _ < (root (2^s):ℝ)+1 at hl
  rw [Nat.cast_pow,Nat.cast_ofNat] at h hl
  rw [approx,pile,clip_val,weight_val,← mul_div_assoc,mul_one,
    read_of_mem ⟨by positivity,(div_le_iff₀ (by positivity)).mpr
      (h.trans (by nlinarith [core_range.2,show (0:ℝ) < 2^s by positivity]))⟩,
    lt_div_iff₀ (by positivity),div_le_iff₀ (by positivity),
    sub_mul,div_mul_cancel₀ _ (by positivity)]
  exact ⟨by linarith,h⟩

theorem endpoint_bounds (s e) :
    boundary e - 1/(2:ℝ)^s < (endpoint s e).val ∧ (endpoint s e).val ≤ boundary e := by
  rw [endpoint,remove_val,weight_val]
  have hu : 1/(2:ℝ)^(e+4) ≤ 1/16 := by
    apply one_div_le_one_div_of_le (by norm_num)
    exact (show (16:ℝ) = 2^4 by norm_num).trans_le
      (pow_le_pow_right₀ (by norm_num) (by omega))
  rw [boundary]
  exact ⟨lt_max_of_lt_left (by linarith [(approx_bounds s).1]),
    max_le (by linarith [(approx_bounds s).2]) (by linarith [core_range.1])⟩

theorem Fast.endpoint (ha : Fast p x a) (hb : Fast p x b)
    (hu : Small p (fun i => allowance (a i))) (hs : Small p b) :
    Fast p x (fun i => Machine.endpoint (a i) (b i)) := by
  have ht := (ha.dyadic hu.stage hu.dyadic).root hu.dyadic
  have hf := (ha.weight hu.stage).pile ht (hu.dyadic.mono (fun _ => root_le _))
  exact hf.remove (hb.inc.inc.inc.inc.weight hs.inc.inc.inc.inc)

end Competing.Calendar.Machine
