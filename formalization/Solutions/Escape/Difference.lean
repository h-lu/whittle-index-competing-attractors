module
public import Solutions.Escape.Preserve

/-! Transmission of a perturbation at one full marker. All cross
signals vanish on both trajectories. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Competing.Memory Function
namespace Competing.Calendar
variable {n t s r j : ℕ} {P : Layout n} {w δ ε : ℚ} {θ : Trim n} {v : Values n} {q : ℝ}

namespace Scene
variable {R : Scene P w δ ε θ v q} {x : Space n} {y : ℕ → ℝ} {k : ℕ} {e r₀ : ℝ}

section
variable {X : Type} [Fintype X] {C : Circuit X} {a g : X}
  {θ : Trim C.n} {v : Values C.n} {x u : Space C.n} {i : Fin C.n}
  {R : Scene C.layout w δ ε θ v q}

def Sole (R : Scene C.layout w δ ε θ v q) (t : ℕ) :=
  R.Live t ∧ ∀ s, R.Live s → s ≡ t [MOD period C.n]

theorem Sole.back_off (ht : R.Sole t) (hl : half C.n ≤ t) :
    R.Side (t-half C.n) ∧ ¬R.Live (t-half C.n) := by
  refine ⟨R.side_mod (R.side ht.1) ((shrink (cross_phase hl)).trans (pair_shift ..)),fun h => ?_⟩
  have he := (cross_phase hl).symm.trans (ht.2 _ h)
  have hh : half C.n ≡ 0 [MOD period C.n] :=
    Nat.ModEq.rfl.add_left_cancel (by rw [add_zero];exact he : t+half C.n ≡ t+0 [MOD period C.n])
  have := half_pos C.n
  exact this.ne' (hh.eq_of_lt_of_lt (by unfold period;omega) (length_pos _))

def sample (R : Scene C.layout w δ ε θ v q) (y : ℕ → ℝ) := rows (R.B.gates y)

theorem Shifted.difference (hp : R.Shifted x k ((δ:ℝ)/2) e y) (hv : amount y = R.V x)
    (hh : R.Sole t) (ht : lateMark C.n w ≤ t) (hm : R.V x t = 1)
    (hx : R.V x (t+period C.n) = R.V x t) (i : Fin C.n) :
    R.B.raw i (y (t+period C.n+slot i.succ)) = R.pre x (t+period C.n) i +
      (C.send (R.sample y t) i false - C.send (R.row x t) i false) +
      (if t+period C.n+slot i.succ = k then e else 0) / w := by
  have h₁ := (mark_bounds _ _).trans ht
  have h₂ : settledDay C.n w ≤ t+period C.n := by unfold lateMark at ht;omega
  have h₃ : memory C.n+3 ≤ t+period C.n+slot i.succ := by unfold settledDay at h₂;omega
  have hb : steady C.n + half C.n ≤ t := by unfold span period at h₁;omega
  obtain ⟨hd,hn⟩ := hh.back_off (by omega)
  have hy := hp.empty_row hv (by omega) hd hn
  have hz := R.dormant hp.source hd hn
  have hp' := (hp.slot_route h₂ (by rw [hv,hx,hm]) i.succ).2
  have hu := (R.route hp.source h₂ (R.live_next.mpr hh.1) i.succ).2
  have hw : (w:ℝ) ≠ 0 := R.tuned.room.real.ne'
  have hb' : lift C.n true ≤ t := by simp [lift];omega
  rw [pre,Board.raw,Board.raw,hp.delayed h₃,R.delay hp.source h₃,hv,
    R.built.valid.route R.built.safe hp',R.built.valid.route R.built.safe hu,
    C.slot_sum w δ,C.slot_sum w δ,row_base,row_base,row_take true _ hb',row_take true _ hb']
  change (_ + (w:ℝ) * (C.send (R.sample y t) i false +
    C.send (R.sample y (t-half C.n)) i true) + _ - _) / w =
    (_ + (w:ℝ) * (C.send (R.row x t) i false + C.send (R.row x (t-half C.n)) i true) - _) / w + _ + _
  rw [hz,show R.sample y (t-half C.n) = 0 from hy]
  field_simp
  ring

end
end Scene
end Competing.Calendar
