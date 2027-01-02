module
public import Solutions.Component.Rows

/-! Exact equations at a persistent marker and all its slots,
including the opposite row and the single output feedback. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Competing.Memory Function
namespace Competing.Calendar
variable {n t s r j : ℕ} {P : Layout n} {w δ ε : ℚ} {θ : Trim n} {v : Values n} {q : ℝ}

namespace Scene
variable (R : Scene P w δ ε θ v q) {x u : Space n}

def drift (x : Space n) (t : ℕ) (i : Fin n) :=
  R.B.shift i (R.V x) (t+slot i.succ) 0

theorem drift_eq (hx : x ∈ R.S) (ht : settledDay n w ≤ t) (hh : R.Live t) (i) :
    R.drift x t i = faint i (R.V x) (t+slot i.succ) / 1000000 := by
  rw [drift, Board.shift, R.heated hx (by have := enoughDay n w;omega) hh,
    sub_self,mul_zero,zero_add,add_zero, Schedule.η,Rat.cast_div,Rat.cast_ofNat]
  field_simp [R.built.valid.lam.ne']

theorem drift_bound (hx : x ∈ R.S) (ht : settledDay n w ≤ t) (hh : R.Live t) (i) :
    R.drift x t i ∈ Set.Icc (0:ℝ) (1/1000000) := by
  rw [R.drift_eq hx ht hh]
  exact ⟨div_nonneg (faint_unit ..).1 (by norm_num),
    div_le_div_of_nonneg_right (faint_unit ..).2 (by norm_num)⟩

theorem frac : R.β / w ∈ Set.Icc (0:ℝ) (1/400) :=
  ⟨div_nonneg R.par.1 R.tuned.room.real.le,(div_le_iff₀ R.tuned.room.real).mpr
    (by linarith [R.par.2,R.tuned.room.rate'])⟩

def pre (x : Space n) (t : ℕ) (i : Fin n) := R.B.raw i (R.Y x (t+slot i.succ))
theorem reads (x t i) : R.row x t i = read (R.pre x t i) := rfl

def outgoing (x : Space n) (t : ℕ) (i : Fin n) := R.B.extInput i (R.V x) (t+slot i.succ)
theorem out_pos (x t i) : 0 ≤ R.outgoing x t i := by
  rw [outgoing,Board.extInput]
  refine mul_nonneg (by split <;> norm_num) ?_
  exact (avg_bounds (v := g₂ ∘ R.V x) (t := t+slot i.succ) (slot_pos i)
    (period_lt _) (fun _ _ => read_le _)).1

section CircuitEquations
variable {X : Type} [Fintype X] {C : Circuit X} {a : X}
  {θ : Trim C.n} {v : Values C.n} {x u : Space C.n} {i : Fin C.n}
  (R : Scene C.layout w δ ε θ v q)

theorem marker (hc : C.Valid) (hx : x ∈ R.S) (ht : settledDay C.n w ≤ t)
    (hh : R.Live t) :
    R.Y x (t+period C.n) = (δ:ℝ) - R.β - (1+2*(δ:ℝ))*mean C.n (R.V x) (t+period C.n)
      + (w:ℝ)/4 * R.row x t C.output := by
  have hv := R.route hx (ht.trans (Nat.le_add_right ..)) (R.live_next.mpr hh) 0
  rw [slot_zero, add_zero] at hv
  have he := hc.marker_eq R.built.valid R.built.safe hv.1 hv.2 R.β
  dsimp only at he
  have h0 := row_base (g := R.G x) (0 : Label C.n) t
  rw [slot_zero,add_zero] at h0
  rw [R.residual hx (ht.trans (Nat.le_add_right ..)),add_zero] at he
  rw [he,← show rows (R.G x) t = R.row x t from rfl,← h0];rfl

theorem signal (hx : x ∈ R.S) (ht : settledDay C.n w ≤ t)
    (hh : R.Live t) (hi : C.group i ≠ C.inp) :
    R.pre x (t+period C.n) i =
      C.net (R.row x t) (R.row x (t-half C.n)) i +
      R.outgoing x (t+period C.n) i + R.drift x (t+period C.n) i +
      1/2 - R.β/w - C.avg (R.row x t) C.inp := by
  obtain ⟨h1,h2⟩ := R.route hx (ht.trans (Nat.le_add_right ..)) (R.live_next.mpr hh) i.succ
  have he := Circuit.preclip R.built.valid R.built.safe hi h1 h2 R.β
  dsimp only at he
  have hv : lift C.n true ≤ t := by
    have hh' := enoughDay C.n w
    have he' := lift_lt C.n true
    unfold span at hh';omega
  rw [row_base,row_take true _ hv,R.residual hx (by omega)] at he
  exact he

theorem budget_read (hc : C.Valid) (hp : C.ext C.inp = false)
    (hx : x ∈ R.S) (ht : settledDay C.n w ≤ t)
    (hh : R.Live t) (hi : C.group i = C.inp) :
    R.pre x t i = 1/2 - R.β/w + R.drift x t i := by
  obtain ⟨h1,h2⟩ := R.route hx ht hh i.succ
  have he := hc.input_eq R.built.valid R.built.safe hi hp h1 h2 R.β
  dsimp only at he
  rw [R.residual hx (by omega)] at he
  exact he

end CircuitEquations
end Scene
end Competing.Calendar
