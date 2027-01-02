module
public import Solutions.Birth.Couple

/-! Outside the input slots a single extra uniform draw controls
all potential flips, conditional on a common fair reference word. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset
open scoped Classical
namespace Competing.Memory.Birth
open Mass
variable {p : ℕ}

def rate (d : Field p) (k : Age p) := 2*|d k|

def switched (d : Field p) (w : Word p) (z : Fin (bins (rate d))) : Word p :=
  fun k => if allowed (d k) (w k) ∧ hit (rate d k) z then !(w k) else w k

def many (d : Field p) (w : Word p) :=
  push (flat (Fin (bins (rate d)))) (switched d w)

theorem many_prob (d : Field p) (w) : prob (many d w) :=
  push_prob (uniform_prob (bins_pos _)) _

theorem many_follows (d : Field p) (w) : on (many d w) fun y => follows d (w,y) := by
  unfold many
  refine push_all (P := fun y => follows d (w,y)) (f := switched d w)
    (uniform_prob (bins_pos (rate d))) ?_
  intro z k he
  change w k ≠ switched d w z k at he
  by_cases h : allowed (d k) (w k) ∧ hit (rate d k) z = true
  · refine ⟨fun hz => ?_,h.1⟩
    have ht := h.2
    simp [rate,hz] at ht
    exact (Nat.cast_nonneg _).not_gt ht
  exact (he (ite_eq_right h).symm).elim

theorem flip_diff {p : ℕ} (d : ℚ) (w : Word p) (k : Age p) :
    gate d (w k) * (readBit k (turn k w) - readBit k w) = gate d (w k) * dir d := by
  by_cases h : allowed d (w k)
  · rw [effect h]
  simp [gate,h]

theorem switch_read (d : Field p) (w : Word p) (z : Fin (bins (rate d))) (k : Age p) :
    readBit k (switched d w z) =
      readBit k w + (gate (d k) (w k) * dir (d k)) * bitQ (hit (rate d k) z) := by
  by_cases ha : allowed (d k) (w k)
  · cases he : hit (rate d k) z
    · simp [readBit,switched,he,bitQ]
    have hv := effect (k := k) (w := w) ha
    rw [sub_eq_iff_eq_add'] at hv
    simpa [readBit,switched,ha,he,bitQ,gate] using hv
  simp [gate,readBit,switched,ha]

theorem flip_mean (d : ℚ) (k : Age p) :
    flat (Word p) (fun w => gate d (w k) * (2*|d| * dir d)) = d := by
  rw [half k d (fun _ => 2*|d| * dir d) (fun _ => rfl),prob_const (flat_prob _)]
  linarith [dir_abs d]

theorem many_mean {d : Field p} (hd : ∀ k, rate d k ≤ 1) (k) :
    flat (Word p) (fun w => many d w (readBit k)) = 1/2 + d k := by
  have hh : rate d k ∈ Set.Icc (0:ℚ) 1 := ⟨by unfold rate; positivity, hd k⟩
  have h (w) : many d w (readBit k) =
      readBit k w + gate (d k) (w k) * (2*|d k| *dir (d k)) := by
    rw [many,push_apply]
    simp only [Function.comp_def,switch_read]
    rw [eval_add,prob_const (uniform_prob (bins_pos _)),eval_mul,mean (rate d) k hh,rate]
    ring
  simp only [h,eval_add,bit_mean,flip_mean]

theorem many_valid {d : Field p} (hd : ∀ k, rate d k ≤ 1) :
    Valid (coupled (many d)) (fair p) d :=
  coupled_valid (many_prob _) (many_follows _) (many_mean hd)

end Competing.Memory.Birth
