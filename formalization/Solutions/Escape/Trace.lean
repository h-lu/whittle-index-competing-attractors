module
public import Solutions.Escape.Locked

/-! Matching a terminal orbit to the word orbit by a translation
of its unique marker. -/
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


theorem observe (hg : U.Gains) {r}
    (hx : U.circuit.trace lit w δ ε θ q r ∈ R.S) (t) :
    R.mark t = full U.circuit.n (r+t) := by
  have hc := hg.setting.cycle R.tuned.room R.built R.band
  rw [← R.mark_eq U.response hx Nat.ModEq.rfl,Scene.V,Scene.Y,Scene.orbit,Circuit.trace,
    hc.iterate,hc.full_read]

theorem observe_row (hg : U.Gains) {r}
    (hx : U.circuit.trace lit w δ ε θ q r ∈ R.S)
    (he : r+t ≡ 0 [MOD period U.circuit.n]) :
    R.act (U.circuit.trace lit w δ ε θ q r) t = U.circuit.locked lit (R.β/w) := by
  have hc := hg.setting.cycle R.tuned.room R.built R.band
  have hh : R.Live t := R.mark_live.mpr (by rw [observe hg hx,full,ite_eq_left he];norm_num)
  funext b
  let i := U.circuit.first b
  have hi : U.circuit.group i = b := U.circuit.first_group _
  have hv := R.physical U.response U.pure U.local_control hx (R.side hh) i
  rw [hi] at hv
  rw [← hv]
  change R.B.z i (R.A.y q ((R.D.fluid q)^[t+slot i.succ] (U.circuit.trace lit w δ ε θ q r))) = _
  rw [Circuit.trace,hc.iterate,hc.measured]
  have hj : r+(t+slot i.succ) ≡ slot i.succ [MOD period U.circuit.n] := by
    simpa [add_assoc] using he.add_right (slot i.succ)
  have hz := congrFun (congrFun hc.scalar.gates (r+(t+slot i.succ))) i
  rw [mask_own hj,ite_eq_left rfl] at hz
  exact hz.trans (congrArg (U.circuit.locked lit (R.β/w)) hi)

namespace Station
variable (h : Station R x t)
include h

theorem identify : ∃ r < period U.circuit.n, x = U.circuit.trace lit w δ ε θ q r := by
  obtain ⟨r,hr,he⟩ := complete U.circuit.n t
  rw [add_comm] at he
  have hc := h.gains.setting.cycle R.tuned.room R.built R.band
  let y := U.circuit.trace lit w δ ε θ q r
  have hy : R.D.chain q y := (hc.period_exact v r).chain (R.built.legal.stochastic v)
  obtain ⟨T,hT⟩ := Circuit.scene R.tuned R.built R.band hy
  have hi := inventory h.gains h.decay w δ ε θ v q
  have ht : T.Live t := T.mark_live.mpr (by rw [observe h.gains hT,Calendar.full,ite_eq_left he];norm_num)
  have hm (s) : R.mark s = T.mark s := by
    rw [observe h.gains hT,Calendar.full]
    split
    next hh =>
      rw [R.same U.response (Nat.ModEq.rfl.add_left_cancel (hh.trans he.symm)),h.full]
    next hh =>
      have hn : ¬R.Live s := fun hs => hh (((h.sole.2 _ hs).add_left r).trans he)
      exact R.dead hn R.comp.nonempty.choose_spec
  refine ⟨r,hr,Scene.Match.same U.response U.pure U.local_control (hi.rigid R) (hi.rigid T)
    (fun s => ⟨hm s,?_⟩) h.sink.1 hT⟩
  by_cases hs : R.Live s
  · have he' := h.sole.2 s hs
    rw [R.stored_mod (hi.rigid R) he',T.stored_mod (hi.rigid T) he',
      R.stored_eq (hi.rigid R) h.sink.1 (R.side h.live),
      T.stored_eq (hi.rigid T) hT (T.side ht),h.locked,observe_row h.gains hT he]
  have hn : ¬T.Live s := by rwa [T.mark_live,← hm s,← R.mark_live]
  rw [Scene.stored,Scene.stored,ite_eq_right hs,ite_eq_right hn]

end Station
end Table
end Competing.Calendar.Logic
