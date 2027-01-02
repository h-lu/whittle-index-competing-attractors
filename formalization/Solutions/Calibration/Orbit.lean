module
public import Solutions.Calibration.Period

/-! The total projected covariance for one orbit, in terms of the
reference stationary law and the exact series of controller usages. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Function
open scoped Classical
namespace Competing.Memory.Calibration
open Node Mass Birth
variable {m p : ℕ} {i : Ctrl m} {k l : Age p} {A : Hardware m p} {P : Plan m p}
namespace Screen
variable (F : Screen m) {r j : ℕ} {a b : Bool} {q : ℚ}
open Support
variable {x : V (size m p)} {u : ℝ} {t : ℕ}
open Calendar
variable {n : ℕ} {G : Screen (2*n)} {D : Hardware (2*n) (memory n)}
  {y : ℕ → ℝ}

theorem command_usage (h : A.Legal) (hx : simplex x) (hp : A.Preset x) (q) :
    usage q x = A.command (A.y q x) (clip 1 (-A.y q x)) := by
  funext i
  rw [h.amount_eq q hx hp,Hardware.command,Hardware.inputs]
  split
  · rfl
  next he =>
    rcases ref_iff.mp (Bool.eq_false_iff.mpr he) with rfl|rfl <;>
      simp only [parts,ref_one,ref_two,Bool.false_eq_true,two_ne_one,↓reduceIte,sub_zero,neg_neg,
        Hardware.w,h.one,h.two,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,(clip_one _).1,(clip_one _).2]

theorem adjust_sum (i : Ctrl m) (f : Age p → ℚ) :
    adjust i (∑ k, f k) = ∑ k, adjust i (f k) := by
  unfold adjust
  split <;> simp_all [sum_neg_distrib]

def tally (F : Screen (2*n)) (D : Hardware (2*n) (memory n)) (y : ℕ → ℝ) (a b : Bool) :=
  ∑ t ∈ range (period n), (F.nominal D a b (t+1) D.π +
    ∑ i, D.feed y t i * adjust i (F.gradient D i a b t))

theorem total (hF : G.Repeats D (period n)) (hv : D.Legal) (hy : cyclic n y)
    {q : ℝ} (hx : ∀ t, D.y q (site D y t) = y t) (a b) :
    (∑ t ∈ range (period n), G.noise D a b (t+1) (site D y t) q) = G.tally D y a b := by
  have hu (t) : usage q (site D y t) = D.feed y t := by
    have ht := hv.simulation y (t+2*Calendar.span n)
    rw [command_usage (x := site D y t) hv ht.1 ht.2,hx]
    rfl
  simp only [G.noise_eq,hu,tally,gradient,adjust_add,adjust_sum,mul_add,mul_sum,
    sum_add_distrib]
  simp only [site_formula hv,map_add,Hardware.history,map_sum,sum_add_distrib]
  rw [add_assoc]
  apply congrArg (_ + ·)
  rw [sum_comm (s := range _) (t := univ (α := Age (memory n)))]
  simp_rw [roll hF hy]
  rw [add_comm]
  apply congrArg (_ + ·)
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

end Screen
end Competing.Memory.Calibration
