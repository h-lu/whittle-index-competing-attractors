module
public import Solutions.Timed.Span

/-! Through preparation the divider is idle. Check the lifted path
at the original (unscaled) dates, including entry to the first hold. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Function
namespace Competing.Calendar.Machine
open Timer
namespace Timed

variable {u : Base} {a b i j k s : ℕ}

def Path (x : Clock) (n : ℕ) (y : Clock) := step^[n] (embed x) = embed y

namespace Path
variable {x y z : Clock} {n m : ℕ}

theorem zero (x : Clock) : Path x 0 x := rfl
theorem follow (h : Path x n y) (g : Path y m z) : Path x (n+m) z := by
  rw [Path,add_comm,iterate_add_apply,h];exact g
theorem recast (h : Path x n y) (he : n = m) : Path x m y := he ▸ h
theorem later (h : Path x n y) (t) : step^[n+t] (embed x) = step^[t] (embed y) := by
  rw [add_comm,iterate_add_apply,h]

end Path

theorem takeoff (u n z) : Path (wait u n 0 z) 1 (first u (selector.out z) (n-1)) := rfl

theorem double (u i j a b) : Path (bucket u i j a b) a (bucket u i j 0 (b+2*a)) := by
  induction a generalizing b with
  | zero => simp [Path]
  | succ a ih =>
    have h : Path (bucket u i j (a+1) b) 1 (bucket u i j a (b+2)) := by
      simp [Path,step,embed,bucket,next,grow]
    rw [show b+2*(a+1) = b+2+2*a by omega]
    exact (h.follow (ih (b+2))).recast (by omega)

theorem reload (u i j b) (h : i*u.1+j ≠ 0) :
    ∃ i' j', i'*u.1+j'+1 = i*u.1+j ∧
      Path (bucket u i j 0 b) 1 (bucket u i' j' b 0) := by
  cases j with
  | succ j => exact ⟨i,j,by omega,by simp [Path,step,embed,bucket,next,grow]⟩
  | zero =>
    cases i with
    | zero => simp at h
    | succ i =>
      have hp : 0 < u.1 := Nat.pos_of_ne_zero (by intro he;simp [he] at h)
      exact ⟨i,u.1-1,by rw [Nat.succ_mul];omega,by simp [Path,step,embed,bucket,next,grow]⟩

theorem doubling (hu : 0 < u.1) (he : i*u.1+j = k) (a r) (hr : r = a*2^(k+1)) :
    Path (bucket u i j a 0) (r-a+(k+1)) (warm u r) := by
  induction k generalizing i j a with
  | zero =>
    have hi : i = 0 := Nat.eq_zero_of_not_pos fun h => by
      have := Nat.mul_pos h hu;omega
    have hj : j = 0 := by omega
    subst i j
    norm_num at hr
    have h₁ : Path (bucket u 0 0 0 (0+2*a)) 1 (warm u r) := by
      simp [Path,step,embed,bucket,next,grow,warm,hr,mul_comm]
    exact ((double ..).follow h₁).recast (by omega)
  | succ k ih =>
    obtain ⟨i',j',he',h⟩ := reload u i j (0+2*a) (by omega)
    have h₁ : r = (0+2*a)*2^(k+1) := by rw [hr,pow_succ];ring
    have hl : 0+2*a ≤ r := by rw [h₁];exact Nat.le_mul_of_pos_right _ (by positivity)
    exact (((double ..).follow h).follow (ih (i := i') (j := j') (by omega) _ h₁)).recast (by omega)

theorem generate (hu : 0 < u.1) :
    Path (beginStage u) (repetitions u.1 - 1+u.1^2) (warm u (repetitions u.1)) := by
  have h : (u.1-1)*u.1+(u.1-1)+1 = u.1^2 := by
    have := Nat.le_mul_of_pos_left u.1 hu
    rw [Nat.sub_mul,sq,one_mul];omega
  unfold beginStage
  have ht := doubling (i := u.1-1) (j := u.1-1) hu rfl 1 (repetitions u.1)
    (by rw [h,one_mul];rfl)
  exact ht.recast (by rw [h])

theorem loading (u n m z) :
    Path (wait u n m z) m (wait u n 0 (selector.tick^[m] z)) := by
  induction m generalizing z with
  | zero => exact Path.zero _
  | succ m ih =>
    have h : Path (wait u n (m+1) z) 1 (wait u n m (selector.tick z)) := by
      simp [Path,step,embed,next,load,wait]
    rw [iterate_succ_apply]
    exact (h.follow (ih _)).recast (by omega)

theorem prepared (hu : 0 < u.1) :
    Path (beginStage u) (overhead u.1) (first u (chosen u.1 u.2) (repetitions u.1-1)) := by
  have h := ((generate hu).follow (loading u (repetitions u.1) (repetitions u.1)
    (selector.start u))).follow (takeoff ..)
  refine h.recast (by unfold overhead;have := repetitions_pos u.1;omega)


end Timed
end Competing.Calendar.Machine
