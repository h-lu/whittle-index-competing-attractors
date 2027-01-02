module
public import Solutions.Machine.Timer

/-! Exact warm-up duration. The unary doubling loop runs for
2^(s²) - 1 additions and s² transfers between counters. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Function
namespace Competing.Calendar.Machine
namespace Timer

variable {u : Base} {a b i j k s : ℕ}

def Go (x : Clock) (n : ℕ) (y : Clock) := next^[n] x = y

namespace Go
variable {x y z : Clock} {n m : ℕ}

theorem zero (x : Clock) : Go x 0 x := rfl
theorem tick (x : Clock) : Go x 1 (next x) := rfl
theorem follow (h : Go x n y) (g : Go y m z) : Go x (n+m) z := by
  rw [Go,add_comm,iterate_add_apply,h];exact g
theorem recast (h : Go x n y) (he : n = m) : Go x m y := he ▸ h
theorem step (h : Go x n y) : Go x (n+1) (next y) := h.follow (tick y)
theorem later (h : Go x n y) (t) : next^[n+t] x = next^[t] y := by
  rw [add_comm,iterate_add_apply,h]

end Go

def bucket (u : Base) (i j a b : ℕ) : Clock := .inl (u,(i,j),a,b)
def warm (u : Base) (a : ℕ) : Clock := .inr (.inl (u,a,a,selector.start u))

theorem double (u i j a b) : Go (bucket u i j a b) a (bucket u i j 0 (b+2*a)) := by
  induction a generalizing b with
  | zero => simp [Go]
  | succ a ih =>
    have h : Go (bucket u i j (a+1) b) 1 (bucket u i j a (b+2)) := by
      simp [Go,bucket,next,grow]
    rw [show b+2*(a+1) = b+2+2*a by omega]
    exact (h.follow (ih (b+2))).recast (by omega)

theorem reload (u i j b) (h : i*u.1+j ≠ 0) :
    ∃ i' j', i'*u.1+j'+1 = i*u.1+j ∧
      Go (bucket u i j 0 b) 1 (bucket u i' j' b 0) := by
  cases j with
  | succ j => exact ⟨i,j,by omega,by simp [Go,bucket,next,grow]⟩
  | zero =>
    cases i with
    | zero => simp at h
    | succ i =>
      have hp : 0 < u.1 := Nat.pos_of_ne_zero (by intro he;simp [he] at h)
      exact ⟨i,u.1-1,by rw [Nat.succ_mul];omega,by simp [Go,bucket,next,grow]⟩

theorem doubling (hu : 0 < u.1) (he : i*u.1+j = k) (a r) (hr : r = a*2^(k+1)) :
    Go (bucket u i j a 0) (r-a+(k+1)) (warm u r) := by
  induction k generalizing i j a with
  | zero =>
    have hi : i = 0 := Nat.eq_zero_of_not_pos fun h => by
      have := Nat.mul_pos h hu;omega
    have hj : j = 0 := by omega
    subst i j
    norm_num at hr
    have h₁ : Go (bucket u 0 0 0 (0+2*a)) 1 (warm u r) := by
      simp [Go,bucket,next,grow,warm,hr,mul_comm]
    exact ((double ..).follow h₁).recast (by omega)
  | succ k ih =>
    obtain ⟨i',j',he',h⟩ := reload u i j (0+2*a) (by omega)
    have h₁ : r = (0+2*a)*2^(k+1) := by rw [hr,pow_succ];ring
    have hl : 0+2*a ≤ r := by rw [h₁];exact Nat.le_mul_of_pos_right _ (by positivity)
    exact (((double ..).follow h).follow (ih (i := i') (j := j') (by omega) _ h₁)).recast (by omega)

theorem generate (hu : 0 < u.1) :
    Go (beginStage u) (repetitions u.1 - 1+u.1^2) (warm u (repetitions u.1)) := by
  have h : (u.1-1)*u.1+(u.1-1)+1 = u.1^2 := by
    have := Nat.le_mul_of_pos_left u.1 hu
    rw [Nat.sub_mul,sq,one_mul];omega
  unfold beginStage
  have ht := doubling (i := u.1-1) (j := u.1-1) hu rfl 1 (repetitions u.1)
    (by rw [h,one_mul];rfl)
  exact ht.recast (by rw [h])

end Timer
end Competing.Calendar.Machine
