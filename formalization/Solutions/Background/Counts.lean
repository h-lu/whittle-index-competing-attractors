module
public import Solutions.Background.Signal

/-! Normalized controller counts and the two threshold comparisons. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Function
open scoped Classical
namespace Competing

open Memory Memory.Node Colony
namespace Background
variable {m p N K t u : ℕ} {P : Plan m p}

variable {x : Row m p N} {η : ℝ}
def cap (P : Plan m p) (x : Row m p N) := ((cohort x).card:ℝ)/mass P N
def service (P : Plan m p) (x : Row m p N) (a : Fin N → Bool) :=
  ((cohort x).filter (fun i => a i)).card / mass P N
def useC (P : Plan m p) (K) (x : Row m p N) := service P x (take K x)

theorem cohort_total (x : Row m p N) :
    (cohort x).card = (members x (c1 m)).card + (members x (c2 m)).card := by
  have he : cohort x = members x (c1 m) ∪ members x (c2 m) := by
    ext;simp [members,lane_iff]
  rw [he]
  apply card_union_of_disjoint
  simp only [disjoint_left,members,mem_filter,mem_univ,true_and]
  exact fun _ h h' => two_ne_one _ (Node.ctrl.inj (h'.symm.trans h))

theorem precise.close (h : precise P η x) (ha : P.Admissible) (hn : 0 < N) :
    |cap P x-1| ≤ 2*η := by
  have hm := mass_pos ha hn
  have hs : P.width (c1 m) + P.width (c2 m) = 1 := by rw [ha.one,ha.two];norm_num
  have he : (P.width (c1 m):ℝ) + P.width (c2 m) = 1 := by exact_mod_cast hs
  rw [cap,cohort_total,Nat.cast_add,abs_le]
  have h₁ := abs_le.mp (h (c1 m))
  have h₂ := abs_le.mp (h (c2 m))
  constructor
  · rw [le_sub_iff_add_le,le_div_iff₀ hm]
    linarith [congrArg (mass P N * ·) he]
  rw [sub_le_iff_le_add,div_le_iff₀ hm]
  linarith [congrArg (mass P N * ·) he]

theorem service_range (hm : 0 < mass P N) (x : Row m p N) (a) :
    service P x a ∈ Set.Icc (0:ℝ) (cap P x) := by
  refine ⟨div_nonneg (Nat.cast_nonneg _) hm.le,div_le_div_of_nonneg_right ?_ hm.le⟩
  exact Nat.cast_le.mpr (card_filter_le ..)

theorem clip_eq (hm : 0 < mass P N) (K) (x : Row m p N) :
    useC P K x = clip (cap P x) (-signal P K x) := by
  change ((taken x K).card:ℝ) / _ = _
  rw [← mul_right_inj' hm.ne',mul_div_cancel₀ _ hm.ne',clip_scale hm,cap,
    mul_div_cancel₀ _ hm.ne',mul_neg,signal,mul_div_cancel₀ _ hm.ne',neg_sub,Colony.amount,Nat.cast_min]
  congr 1
  rcases le_total K (high x).card with h|h
  · rw [Nat.sub_eq_zero_of_le h,Nat.cast_zero,max_eq_right (sub_nonpos.mpr (by exact_mod_cast h))]
  rw [Nat.cast_sub h,max_eq_left (sub_nonneg.mpr (by exact_mod_cast h))]

theorem rise_iff (hm : 0 < mass P N) :
    rise x K ↔ 13/20 * cap P x ≤ -signal P K x := by
  rw [cap,signal,← neg_div,← mul_div_assoc,div_le_div_iff_of_pos_right hm,neg_sub]
  have he : rise x K ↔ 20*((high x).card:ℝ) + 13*(cohort x).card ≤ 20*(K:ℝ) := by
    unfold rise;norm_cast
  rw [he];constructor <;> intro h <;> linarith

theorem fall_iff (hm : 0 < mass P N) :
    fall x K ↔ -signal P K x ≤ 7/20 * cap P x := by
  rw [cap,signal,← neg_div,← mul_div_assoc,div_le_div_iff_of_pos_right hm,neg_sub]
  have he : fall x K ↔ 20*(K:ℝ) ≤ 20*((high x).card:ℝ) + 7*(cohort x).card := by
    unfold fall;norm_cast
  rw [he];constructor <;> intro h <;> linarith

end Background
end Competing
