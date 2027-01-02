module
public import Solutions.Component.Low

/-! Assemble simultaneous rows by taking one reading at each
physical gate's own slot. Both lag types index actual past rows. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Competing.Memory Function
namespace Competing.Calendar
variable {n t s r j : ℕ} {P : Layout n} {w δ ε : ℚ} {θ : Trim n} {v : Values n} {q : ℝ}

def rows {n} (g : ℕ → Fin n → ℝ) (t : ℕ) (i : Fin n) := g (t+slot i.succ) i

theorem row_take {g : ℕ → Fin n → ℝ} (b) (l : Label n) (h : lift n b ≤ t) :
    takeAt g (t+period n+slot l) l b = rows g (t-lift n b) := by
  funext i
  rw [takeAt,back,wire,edge_ticks,rows]
  have hh := shift b i.succ l
  congr 2
  change t+period n+slot l - lag b i.succ l = _
  omega

theorem row_base {g : ℕ → Fin n → ℝ} (l : Label n) (t) :
    takeAt g (t+period n+slot l) l false = rows g t := by
  simpa [lift] using row_take (g := g) (t := t) false l (by simp [lift])

theorem from_slot {i : Fin n} {k : Step n} (ht : span n ≤ t) (hk : residue k = slot i.succ) :
    back (t+slot i.succ) k ≡ t [MOD period n] := by
  have hh := reached (k := k) (show span n ≤ t+slot i.succ by omega)
  unfold reaches at hh
  rw [hk] at hh
  exact Nat.ModEq.rfl.add_right_cancel hh.symm

def settledDay (n : ℕ) (w : ℚ) := memory n+3+after n (count n) (rounds w) + 2*span n
theorem enoughDay (n w) : memory n+3+span n ≤ settledDay n w := by unfold settledDay;omega

namespace Scene
variable (R : Scene P w δ ε θ v q) {x u : Space n}

def row (x : Space n) := rows (R.G x)

theorem row_unit (x t i) : R.row x t i ∈ Set.Icc (0:ℝ) 1 := R.gates _ _ _
theorem cr (t i) : Continuous fun x => R.row x t i := R.cg _ _
theorem advance_r (x t) : R.row (R.F x) t = R.row x (t+period n) := by
  funext i
  have h := R.advance x (t+slot i.succ) 1
  rw [iterate_one,Nat.mul_one,add_right_comm] at h
  change R.B.z i (R.Y _ _) = _
  rw [Y,h];rfl

theorem align_r (hx : x ∈ R.S) (he : t ≡ s [MOD period n]) :
    ∃ u ∈ R.S, R.row u s = R.row x t := by
  obtain ⟨u,hu,h⟩ := R.align hx he
  refine ⟨u,hu,?_⟩
  funext i
  have hh : R.orbit u (s+slot i.succ) = R.orbit x (t+slot i.succ) := by
    rw [add_comm,add_comm t,orbit,orbit,iterate_add_apply,iterate_add_apply]
    exact congrArg ((R.D.fluid q)^[slot i.succ]) h
  change R.B.z i (R.Y u (s+slot i.succ)) = _
  rw [Y,hh];rfl

theorem residual (hx : x ∈ R.S) (ht : settledDay n w ≤ t) :
    R.B.residual R.β (R.V x) (R.Y x) t = 0 := by
  rw [Board.residual, R.delay hx (by have := enoughDay n w;omega),sub_self]

theorem route (hx : x ∈ R.S) (ht : settledDay n w ≤ t) (hh : R.Live t) (l : Label n) :
    Active l (R.V x) (t+slot l) ∧ Slots l (R.Y x) (t+slot l) := by
  have hk : 0 < (R.error:ℝ) := Rat.cast_pos.mpr R.tuned.error
  have h1 := slot_lt l
  have h2 : slot l ≤ span n := by unfold span period;omega
  exact (R.track hx _).routed_pair R.tuned.stable R.built.safe
    (R.tuned.narrow' 0 le_rfl (by positivity)) (by unfold settledDay at ht;omega)
    le_rfl (u := t) (by omega) (by omega) (by omega) (by linarith [hh x hx]) Nat.ModEq.rfl

theorem heated (hx : x ∈ R.S) (ht : span n ≤ t) (hh : R.Live t) (i : Fin n) :
    heat i (R.V x) (t+slot i.succ) = 1 := by
  refine heat_full fun k hk => ?_
  linarith [(R.live_iff (from_slot ht hk)).mpr hh x hx]

theorem live_next : R.Live (t+period n) ↔ R.Live t := R.live_iff (by simp [Nat.ModEq])

end Scene
end Competing.Calendar
