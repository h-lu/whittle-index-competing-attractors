module
public import Solutions.Find.Print

/-! Totality and soundness of the search. The calibrated rational
laws give a successful certificate at any requested precision. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset
open scoped Classical
namespace Competing
open Alg
variable {X U : Type} [Primcodable U] {u : X → U}
namespace Calendar
open Memory
namespace Find
variable {Y : Type} [Fintype Y] (V : Logic.Table Y) (v : Y → ℚ) {w δ ε κ b : ℚ}

open Filter Topology Logic.Table

theorem center_exact (w δ ε : ℚ) (θ : Trim V.circuit.n) :
    realVec (toVec (V.circuit.centerPt lit w δ ε θ)) = V.circuit.centerPt lit w δ ε θ := by
  have hr : Reads (fun _ : Unit => (0:ℕ)) (fun _ => θ) := fun _ _ _ => PR.const _
  exact (V.circuit.center_pr lit (hr.device (PR.const ε) (V.circuit.layout.board w δ).table)).recover ()

theorem charge_pos (hb : 0 < b) (s) : 0 < charge b s := by unfold charge;positivity

theorem reset (hw : Kick.Tuned V.circuit.layout w κ δ) (hb : 0 < b) :
    ∃ e < b, Memory.Table.Slow (memory V.circuit.n) e ∧
      (V.circuit.layout.board w δ).table.perturb (V.trim w δ e) ∧
      V.Calibrated w δ e (V.trim w δ e) := by
  have hh := V.installation (hw.room.ready V.valid.layout_valid)
  obtain ⟨r,hr,he⟩ := Metric.eventually_nhds_iff.mp hh
  obtain ⟨l,hl,hl'⟩ := exists_rat_btwn hr
  obtain ⟨e,he',hs⟩ := Memory.Table.Slow.exists_small (memory V.circuit.n) _
    (lt_min hb (Rat.cast_pos.mp hl))
  have hu : dist e (0:ℚ) < r := by
    rw [Rat.dist_eq, Rat.cast_zero,sub_zero,abs_of_pos (Rat.cast_pos.mpr hs.pos)]
    exact (Rat.cast_lt.mpr (lt_min_iff.mp he').2).trans hl'
  exact ⟨e,(lt_min_iff.mp he').1,hs,(he hu).1,(he hu).2 hs⟩

theorem complete (hg : V.Gains) (hw : Kick.Tuned V.circuit.layout w κ δ)
    (hb : 0 < b) (s : ℕ) : ∃ t, Valid V w δ b s t := by
  obtain ⟨e,he,hs,ht,hc⟩ := reset V hw (charge_pos hb s)
  obtain ⟨l,hl⟩ := table_complete (V.trim w δ e)
  have hu := hw.assemble V.valid.layout_valid hs ht
  obtain ⟨k,a,hk⟩ := Circuit.Setting.pulse_exists hu (center_exact V w δ e (V.trim w δ e))
    hg.setting hw V.alarm_gate (sizeBall_pos _ hs.pos hw.delta)
  obtain ⟨i,hi,hj⟩ := ((eventually_ge_atTop s).and
    (Inside.exists_large hw.width hs.pos hw.delta hk.1 V.circuit.n)).exists
  refine ⟨(e,l,k,a,i),?_⟩
  simp only [Valid,hl]
  exact ⟨he,hs,ht,hc,hk,hi,hj⟩

theorem control (hg : V.Gains) (hw : Kick.Tuned V.circuit.layout w κ δ)
    {s t} (ht : Valid V w δ b s t) :
    V.circuit.Control lit w δ t.1 (table V.circuit.n t.2.1) (tune V v w δ t) := by
  obtain ⟨_,hs,hr,_,hk,_,hj⟩ := ht
  have hu := hw.assemble V.valid.layout_valid hs hr
  exact hg.setting.in_control hw.room hu (center_exact V w δ _ _) hk hj _ _

theorem producer (hg : V.Gains) (hw : Kick.Tuned V.circuit.layout w κ δ)
    (hb : 0 < b) :
    ∃ c : Program, ∀ s : ℕ, ∃ t, Valid V w δ b s t ∧
      Prints c s (result V v w δ t).code := by
  obtain ⟨c,hc⟩ := run V v w δ b
  exact ⟨c,fun s => (hc s).2 ((hc s).1.mpr (complete V hg hw hb s))⟩

end Find
end Calendar
end Competing
