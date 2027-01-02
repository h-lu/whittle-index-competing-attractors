module
public import Solutions.Background.Common
public import Solutions.Reuse.PriorityMean

/-! Controller counts and prefix_mass mass for the actual labelled process. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Function
open scoped Classical
namespace Competing

open Memory Memory.Node Colony
open Background
namespace Empirical
variable {m p N K t u : ℕ} {P : Plan m p}

variable {b : Budget} {η : ℝ}

def point (b : Budget) (x : Row m p b.N) := Cell.pt (cell b x)

theorem simplex (x : Row m p b.N) : Competing.simplex (point b x) := (cell b x).simplex

variable (b) (x : Row m p b.N)
theorem at_state (j : State (size m p)) :
    point b x j = (#{i | num (x i) = j}:ℝ)/b.N := rfl

theorem sum_state (U : Finset (State (size m p))) :
    ∑ j ∈ U, point b x j = (#{i | num (x i) ∈ U}:ℝ)/b.N := by
  simp only [at_state,← sum_div]
  congr 1
  simp only [← sum_boole]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => by simp

theorem measure (j : Ctrl m) :
    P.device.measured (point b x) j = ((members x j).card:ℝ)/Background.mass P b.N := by
  rw [Hardware.measured,widths,at_state,Memory.place,members]
  simp only [Equiv.apply_eq_iff_eq]
  change _/(P.ε:ℝ) = _
  unfold Background.mass;ring

theorem capacity :
    P.device.capacity (point b x) = cap P x := by
  rw [Hardware.capacity,measure,measure,cap,cohort_total,Nat.cast_add,add_div]

theorem prefix_mass :
    scan m p (point b x) = ((high x).card:ℝ)/b.N := by
  rw [scan_eq,through,sum_state]
  simp only [mem_Iic,← above_iff,high]

theorem reading :
    P.device.y b.alpha (point b x) = signal P b.K x := by
  rw [Hardware.y,prefix_mass,Budget.alpha,← sub_div,signal,Background.mass]
  change _/(P.ε:ℝ) = _
  ring

theorem allocation (h : P.Admissible) :
    P.device.allocation b.alpha (point b x) = useC P b.K x := by
  rw [h.legal.active (simplex x),capacity,reading,clip_eq (mass_pos h (b.pos.trans b.lt))]

theorem width (h : P.Admissible) (hp : precise P η x) (j : Ctrl m) :
    |P.device.measured (point b x) j - P.device.w j| ≤ η := by
  have hm := mass_pos h (b.pos.trans b.lt)
  rw [measure,Hardware.w]
  change |_- (P.width j:ℝ)| ≤ _
  rw [← mul_le_mul_iff_left₀ hm,← abs_of_pos hm,← abs_mul,abs_of_pos hm,sub_mul,
    div_mul_cancel₀ _ hm.ne',mul_comm (P.width j:ℝ)]
  exact hp _

end Empirical
end Competing
