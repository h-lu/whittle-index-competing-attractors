module
public import Solutions.Machine.Targets
public import Solutions.Queue.Service

/-! Exact queue service by natural arithmetic. An unfinished step
multiplies only by the current date. A completed target replaces
the entire fraction, so successive target denominators never pile up. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Function
namespace Competing.Calendar.Machine

abbrev Meter := Fraction × ℕ
def decoded (m : Meter) := (ratio m.1,m.2)

def update (n : ℕ) (m : Meter) (z : Fraction) : Meter :=
  let a := m.1.1*n
  let b := m.1.2*n
  let r := m.1.2
  if z.2 = 0 then m else
  if z.1*b+r*z.2 < a*z.2 then ((a-r,b),m.2) else
  if (a+r)*z.2 < z.1*b then ((a+r,b),m.2) else
  (z,m.2+1)

def serve (n : ℕ) (v : ℚ × ℕ) (t : Option ℚ) :=
  match t with
  | none => v
  | some x =>
    let h := max (v.1-1/(n:ℚ)) (min x (v.1+1/(n:ℚ)))
    (h, if h = x then v.2 + 1 else v.2)

theorem down_iff {a r b c d : ℕ} (hb : 0 < b) (hd : 0 < d) :
    c*b+r*d < a*d ↔ (c:ℚ)/d < (a:ℚ)/b - (r:ℚ)/b := by
  rw [← sub_div,div_lt_div_iff₀ (by positivity) (by positivity),sub_mul,lt_sub_iff_add_lt]
  exact_mod_cast Iff.rfl

theorem up_iff {a r b c d : ℕ} (hb : 0 < b) (hd : 0 < d) :
    (a+r)*d < c*b ↔ (a:ℚ)/b + (r:ℚ)/b < (c:ℚ)/d := by
  rw [← add_div,div_lt_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast Iff.rfl

theorem update_eq {n : ℕ} {m : Meter} (hn : 0 < n) (hm : 0 < m.1.2)
    (z : Fraction) : decoded (update n m z) = serve n (decoded m) (value z) := by
  rcases m with ⟨⟨a,r⟩,j⟩
  rcases z with ⟨c,d⟩
  change 0 < r at hm
  by_cases hd : d = 0
  · simp [value,hd,update,serve]
  have hv := Nat.pos_of_ne_zero hd
  have hb := Nat.mul_pos hm hn
  simp only [value,hv,ite_true,serve,decoded,ratio,update,ite_eq_right hd]
  have hp : ((a*n:ℕ):ℚ)/(r*n:ℕ) = (a:ℚ)/r := by push_cast;field_simp
  have hq : (r:ℚ)/(r*n:ℕ) = 1/(n:ℚ) := by push_cast;field_simp
  have h₁ := down_iff (a := a*n) (r := r) (c := c) hb hv
  have h₂ := up_iff (a := a*n) (r := r) (c := c) hb hv
  rw [hp,hq] at h₁ h₂
  have hg : (0:ℚ) < 1/n := by positivity
  split
  next h =>
    have he := h₁.mp h
    have hu : r ≤ a*n := Nat.le_of_mul_le_mul_right
      (by omega : r*d ≤ a*n*d) hv
    simp only [max_eq_left ((min_le_left ..).trans he.le),ite_eq_right he.ne',
      Nat.cast_sub hu,sub_div,hp,hq]
  next h =>
    split
    next k =>
      have he := h₂.mp k
      simp only [min_eq_right he.le,max_eq_right (by linarith : (a:ℚ)/r-1/n ≤ (a:ℚ)/r+1/n),ite_eq_right he.ne,
        Nat.cast_add,add_div,hp,hq]
    next k =>
      simp only [min_eq_left (le_of_not_gt (mt h₂.mpr k)),
        max_eq_right (le_of_not_gt (mt h₁.mpr h)),ite_true]

end Competing.Calendar.Machine
