module
public import Solutions.Escape.Commit

/-! Identify the entire logical row with the locked word. The
inactive opposite residue makes the weak input offset vanish. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Function
open scoped Classical
namespace Competing.Calendar.Logic
variable {Y : Type} [Fintype Y]

namespace Table
open Gate
variable {U : Table Y} {w δ ε : ℚ} {q : ℝ} {t s : ℕ}
  {θ : Trim U.circuit.n} {v : Values U.circuit.n} {x u : Space U.circuit.n}
  {R : Scene U.circuit.layout w δ ε θ v q}

namespace Station
variable (h : Station R x t)
include h

theorem budget : R.act x t input = 1/2 - R.β/w := by
  have hn : ¬R.Live (t+half U.circuit.n) := by
    intro hh
    have hh' := h.sole.2 _ hh
    have he : half U.circuit.n ≡ 0 [MOD period U.circuit.n] :=
      Nat.ModEq.rfl.add_left_cancel (show t+half U.circuit.n ≡ t+0 [MOD period U.circuit.n]
        by rwa [add_zero])
    have hp := half_pos U.circuit.n
    exact hp.ne' (he.eq_of_lt_of_lt (by unfold period;omega) (length_pos _))
  have hz : R.mark (t+half U.circuit.n) = 0 :=
    le_antisymm (le_of_not_gt (mt R.mark_live.mpr hn)) (R.mark_unit _).1
  have he := R.inp_avg U.response U.pure h.sink.1 h.live
  rw [Scene.budget,hz,zero_div,add_zero] at he
  exact he

theorem stopped (j) : R.act x t (work j) = 0 := by
  rw [h.fixed _ (by simp),eqn,h.muted]
  exact read_zero ((U.P.sleep (R.act_unit ..) (R.act_unit ..) (R.act_unit ..)
    (fun i => R.act_unit x t (work i)) j).trans (by norm_num))

theorem clocked : R.act x t clock = 1 := by
  have hp := h.gains.rate
  have hy := mul_nonneg (show 0 ≤ (U.R:ℝ) by linarith) (R.act_unit x t clock).1
  rw [h.fixed _ (by simp),eqn,h.rest.source,h.muted]
  exact read_one (by linarith)

theorem silent : R.act x t tape = 0 := by
  rw [h.fixed _ (by simp),eqn,h.rest.source,h.muted]
  exact read_zero (by linarith [(R.act_unit x t input).1])

theorem locked : R.act x t = U.circuit.locked lit (R.β/w) := by
  have hh := h.rest
  have hx := h.sink.1
  have ho : R.act x t outside = 1 := by
    have hv : R.act x t outside = boost (R.mark t) := (flow R h.live).external x hx
    rw [hv,h.full,boost_one]
  have hf : R.act x t fire = 0 := (flow R h.live).fired x hx
  have hc := no_conflict R h.live x hx
  have ht (i) : R.act x t (time i) = 0 := by
    rw [hh.times,h.muted,h.clocked]
    cases i <;> norm_num [delay,read,Memory.clip]
  funext i
  cases i
  case latch b => cases b <;>
    simp [Circuit.locked,Circuit.atZero,show U.circuit.inp = input from rfl,lit,h.negative,h.committed]
  case first i b => simpa [Circuit.locked,Circuit.atZero,show U.circuit.inp = input from rfl,lit] using (hh.signed i b).1
  case toggle i b => simpa [Circuit.locked,Circuit.atZero,show U.circuit.inp = input from rfl,lit] using (hh.signed i b).2.1
  case finalPair i b => simpa [Circuit.locked,Circuit.atZero,show U.circuit.inp = input from rfl,lit] using (hh.signed i b).2.2
  all_goals simp [Circuit.locked,Circuit.atZero,show U.circuit.inp = input from rfl,lit,h.budget,h.silent,ho,
    hh.source,hc,h.calm,hf,h.muted,hh.start,active_one,h.clocked,hh.small,
    h.stopped,hh.pieces,hh.absolute,ht,hh.weights,hh.carried,hh.offsets]

end Station
end Table
end Competing.Calendar.Logic
