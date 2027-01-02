module
public import Solutions.Detector.Quiet

/-! Check every logical row at the intermediate orbit. In particular,
the tape varies, suppression is off, and neither latch is positive. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Function
open scoped Classical
namespace Competing.Calendar
open Memory Memory.Calibration
variable {n : ℕ} {r : ℕ}
namespace Logic.Table
open Gate
variable {Y : Type} [Fintype Y] {U : Table Y} {v : Y → ℚ}
  {w δ ε : ℚ} {β s : ℝ}

def standard (v : Y → ℚ) : Gate Y → ℚ
  | input => 1/2
  | power | outside | ready _ => 1
  | work i => v i
  | _ => 0

def interim (v : Y → ℚ) (s : ℝ) (i : Gate Y) :=
  if i = input then 1/2-s else if i = tape then s else (standard v i:ℝ)

def baseRow (U : Table Y) (v : Y → ℚ) := fun i => standard v (U.circuit.group i)
def periodRow (U : Table Y) (v : Y → ℚ) (s : ℝ) := U.circuit.clone (interim v s)

theorem interim_unit (h : Quiet U.P v) (hs : s ∈ Set.Icc (0:ℝ) (1/10)) (i) :
    interim v s i ∈ Set.Icc (0:ℝ) 1 := by
  cases i
  case work i => simpa [interim,standard] using h.unit i
  all_goals norm_num [interim,standard]
  all_goals constructor <;> linarith [hs.1,hs.2]

omit [Fintype Y] in
theorem interim_work (v : Y → ℚ) (s) : interim v s ∘ work = fun i => (v i:ℝ) := by
  ext i;simp [interim,standard]

theorem interim_eq (h : Quiet U.P v) (hs : s ∈ Set.Icc (0:ℝ) (1/10)) {i} (hi : i ≠ input) :
    read (U.eqn (interim v s) 0 1 i) = interim v s i := by
  cases i
  case input => contradiction
  case work i =>
    have hh := h.eqn s ⟨hs.1,by linarith [hs.2]⟩ i
    rw [eqn,interim_work]
    simpa [interim,standard] using hh
  case tape =>
    rw [eqn];simp [interim,standard]
    rw [read_of_mem ⟨hs.1,by linarith [hs.2]⟩]
  case ready i =>
    rw [eqn,earlier];split <;> norm_num [interim,standard,read,Memory.clip]
  case latch b =>
    cases b <;> norm_num [eqn,delta,sgn,sign,interim,standard,read,Memory.clip]
  case time b | weightCopy b =>
    cases b <;> norm_num [eqn,interim,standard,guardAt,read,Memory.clip]
  all_goals norm_num [eqn,interim,standard,guardAt,delta,h.silent,Logic.boost_one,
    g₂,read,Memory.clip]


def trial (U : Table Y) (v : Y → ℚ) (s : ℝ) (i : Gate Y) :=
  1/2 - s - (if i = U.circuit.inp then 0 else (U.circuit.cost i:ℝ)) +
    (if U.circuit.ext i then 12 else 0) + U.circuit.weighted (interim v s) i false

theorem trial_eq (U : Table Y) (v : Y → ℚ) (s : ℝ) {i} (hi : i ≠ input) :
    U.trial v s i = U.eqn (interim v s) 0 1 i := by
  have h₁ : U.circuit.weighted 0 i true = 0 := by simp [Circuit.weighted]
  have h₂ : (∑ x, (U.circuit.intended x i:ℝ)*interim v s x) =
      U.circuit.weighted (interim v s) i false + (1/2-s) := by
    have h₃ (x : Gate Y) : (U.circuit.intended x i:ℝ)*interim v s x =
        (U.circuit.coef x i false:ℝ)*interim v s x + (if x = input then 1/2-s else 0) := by
      rw [Circuit.intended,show U.circuit.inp = input from rfl,Rat.cast_add,add_mul]
      by_cases hx : x = input <;> simp [hi,hx,interim]
    simp only [h₃,sum_add_distrib,sum_ite_eq',mem_univ,ite_true,Circuit.weighted]
  have h₃ : g₂ 1 = 1 := read_one (by norm_num)
  rw [trial,ite_eq_right (show i ≠ U.circuit.inp from hi),← U.equation,Circuit.argument,h₁,h₂,h₃]
  ring

theorem trial_read (h : Quiet U.P v) (hs : s ∈ Set.Icc (0:ℝ) (1/10)) (i) :
    interim v s i = read (U.trial v s i) := by
  by_cases hi : i = input
  · subst i
    have hz : U.circuit.weighted (interim v s) U.circuit.inp false = 0 :=
      by simp [Circuit.weighted,U.valid.noInput]
    rw [trial,← show U.circuit.inp = input from rfl,hz,show U.circuit.ext U.circuit.inp = false from rfl]
    simp [show U.circuit.inp = input from rfl,interim]
    exact (read_of_mem ⟨by linarith [hs.2],by linarith [hs.1]⟩).symm
  rw [trial_eq _ _ _ hi,interim_eq h hs hi]

theorem interim_pattern (h : Quiet U.P v) (hp : U.circuit.layout.Room w δ)
    (hq : β ∈ Set.Icc 0 ((δ:ℝ)/20)) :
    Pattern U.circuit.layout w δ β (U.periodRow v (β/w)) := by
  have hs : β/(w:ℝ) ∈ Set.Icc (0:ℝ) (1/10) :=
    ⟨div_nonneg hq.1 hp.real.le,le_trans (le_abs_self _) (Circuit.Setting.ratio hp hq)⟩
  refine ⟨U.valid.layout_valid,hp,hq,fun i => interim_unit h hs _,?_,?_,?_⟩
  · refine sum_eq_zero fun i _ => ?_
    change (U.circuit.matrix _ _:ℝ) * interim v _ (U.circuit.group i) = _
    rw [U.circuit.marker]
    split
    next hi => rw [hi.1,show U.circuit.fire = fire from rfl];simp [interim,standard]
    rw [Rat.cast_zero,zero_mul]
  · intro i;change U.circuit.matrix _ _ = _;simp [U.circuit.marker]
  intro i
  rw [Board.drive]
  simp only [Layout.board,Circuit.layout,periodRow,U.circuit.direct]
  change interim v _ _ = read (1/2 - β/(w:ℝ) - _ + _ +
    U.circuit.send (U.circuit.clone (interim v (β/w))) i false)
  rw [U.valid.cloned,trial_read h hs,trial]
  simp;rfl

theorem interim_compatible {θ : Trim U.circuit.n} (h : U.Calibrated w δ ε θ) (v : Y → ℚ) (s) :
    Compatible (U.projection w δ) ((U.circuit.layout.board w δ).apparatus ε θ)
      (U.periodRow v s) (U.baseRow v) := by
  intro i hi
  apply h
  by_contra! he
  exact hi (by simp [periodRow,Circuit.clone,interim,baseRow,he.1,he.2])

end Logic.Table
end Competing.Calendar
