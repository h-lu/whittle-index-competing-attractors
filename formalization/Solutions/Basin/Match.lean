module
public import Solutions.Basin.Input

/-! Agreement at all responsive gates suffices for full exact
agreement after a memory window. This is a finite-time statement. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Competing.Memory
open Function (iterate_succ_apply')
namespace Competing.Calendar
variable {n t : ℕ} {B : Board n} {ε : ℚ} {θ : Trim n} {q : ℝ}

theorem Board.Built.agree (h : B.Built ε θ) {y z : ℝ}
    (hc : read (-y) = read (-z)) (hd : ∀ i, B.z i y = B.z i z) (j)
    (hj : (B.apparatus ε θ).responsive j = true) :
    let A := B.apparatus ε θ
    A.command y (read (-y)) j = A.command z (read (-z)) j := by
  simp only [Hardware.command,Hardware.inputs,hc]
  by_cases hi : ref j = true
  · have hn : ¬ ∀ k, B.line j k = 0 := by
      intro hz
      exact (by decide : true ≠ false) (hj.symm.trans ((B.table.make ε θ).idle.mpr hz))
    rcases block (of_decide_eq_true hi) with rfl|⟨i,rfl⟩|⟨i,rfl⟩
    · exact (hn (B.end_line)).elim
    · exact (hn (B.flat_line i)).elim
    simp only [gate_ref,ite_true,parts]
    exact congrArg (_ * ·) ((h.valid.weighted i y).symm.trans
      ((congrArg (fun u : ℝ => (B.lam:ℝ)*u) (hd i)).trans (h.valid.weighted i z)))
  simp only [ite_eq_right hi]

theorem Board.Built.generated (h : B.Built ε θ) {x : Space n} (hx : simplex x)
    (q v) (u : ℕ) (hu : 0 < u) :
    let A := B.apparatus ε θ
    let f := (A.arm v).real.fluid q
    f^[u+1] x = h.legal.Q.forward (f^[u] x) + A.impact 0 (A.feed (measureAt B ε θ v q x) u) := by
  have hv := Arm.iter_simplex (h.legal.stochastic v) q hx
  dsimp only
  rw [iterate_succ_apply']
  refine h.legal.regular_mean v (hv u) ?_ _
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hu.ne'
  rw [iterate_succ_apply']
  exact (B.apparatus ε θ).preset_fluid v _ (hv k) _

theorem Board.Built.matching (h : B.Built ε θ) {x u : Space n} {v : Values n} (hx : simplex x)
    (hu : simplex u) (ht : memory n+3 ≤ t)
    (he : ∀ s, t-span n ≤ s → s < t →
      let y := measureAt B ε θ v q x s
      let z := measureAt B ε θ v q u s
      read (-y) = read (-z) ∧ ∀ i, B.z i y = B.z i z) :
    let f := ((B.apparatus ε θ).arm v).real.fluid q
    f^[t] x = f^[t] u := by
  let A := B.apparatus ε θ
  let f := (A.arm v).real.fluid q
  have hv {z : Space n} (hz : simplex z) := Arm.iter_simplex (h.legal.stochastic v) q hz
  refine h.legal.identical (x := fun s => f^[s] x) (y := fun s => f^[s] u)
    (a := A.feed (measureAt B ε θ v q x)) (b := A.feed (measureAt B ε θ v q u))
    (by omega : memory n+2 ≤ t) (hv hx _) (hv hu _)
    (fun s hs _ => h.generated hx q v s (by omega))
    (fun s hs _ => h.generated hu q v s (by omega)) ?_
  intro s hs hl
  obtain ⟨ha,hb⟩ := he s (by rw [span_eq];exact hs) hl
  exact h.agree ha hb

namespace Circuit
variable {X : Type} [Fintype X] {C : Circuit X} {on : X → Bool} {β : ℝ}
  {w δ : ℚ} {θ : Trim C.n} {x u : Space C.n} {v : Values C.n} {r : ℕ}

theorem Valid.matching (h : C.Valid) (hb : (C.layout.board w δ).Built ε θ)
    (hx : simplex x) (hu : simplex u) (ht : memory C.n+3+span C.n ≤ t)
    (ha : ∀ s < t, C.Aligned on w δ β (r+s) (measureAt (C.layout.board w δ) ε θ v q x s))
    (hd : ∀ s < t, C.Aligned on w δ β (r+s) (measureAt (C.layout.board w δ) ε θ v q u s)) :
    let f := ((C.rig w δ ε θ).arm v).real.fluid q
    f^[t] x = f^[t] u := by
  refine hb.matching (q := q) (v := v) hx hu (by omega : memory C.n+3 ≤ t) ?_
  intro s hs hl
  refine ⟨(ha s hl).active.trans (hd s hl).active.symm,fun i => ?_⟩
  by_cases hi : C.openInput (r+s) i
  · exact congrArg _ (h.input_equal hb hx hu (by omega : memory C.n+3 ≤ s) hi
      (fun k hk => ha k (hk.trans hl)) (fun k hk => hd k (hk.trans hl)))
  exact ((ha s hl).fixed i hi).trans ((hd s hl).fixed i hi).symm

end Circuit
end Competing.Calendar
