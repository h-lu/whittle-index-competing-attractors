module
public import Solutions.Detector.Receivers

/-! Install the correction into this very circuit, holding all
marginal slopes, positions and reset widths fixed. -/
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
variable {Y : Type} [Fintype Y] (U : Table Y) {w δ : ℚ}
variable {i : Fin U.circuit.n}

theorem balance (hi : U.circuit.group i = input) (w δ) :
    (U.projection w δ).balanced (U.circuit.layout.board w δ).table (gate i) (stamp i) := by
  intro a
  change ∑ k : Step U.circuit.n, sampleAt (U.coeff a) (stamp i + ticks k) *
      (U.circuit.layout.board w δ).line (gate i) k = _
  simp only [Board.gate_line]
  rw [sampled_slope]
  have hv (j) : U.coeff a j * U.circuit.matrix i (j.succ,false) =
      U.coeff a j * (-1/U.circuit.abundance) := by
    rcases eq_or_ne (U.coeff a j) 0 with hz|hz
    · rw [hz,zero_mul,zero_mul]
    obtain ⟨b,hb⟩ := U.support hz
    rw [U.negative hi hb]
  change (∑ j, U.coeff a j * U.circuit.matrix i (j.succ,false)) = 0
  simp only [hv,← sum_mul,U.total_coeff,zero_mul]

theorem concealed (hi : U.circuit.group i = tape) (w δ) :
    (U.projection w δ).invisible (U.circuit.layout.board w δ).table (gate i) (stamp i) := by
  intro a k hh
  change (U.circuit.layout.board w δ).line (gate i) k = 0
  rw [Board.gate_line]
  by_contra h
  obtain ⟨j,hj,hn⟩ := hit U.valid.valid (U.coeff a) i k hh h
  obtain ⟨b,hb⟩ := U.support hj
  exact hn (U.tape_zero hi hb)

theorem tagged {j} (hj : (U.circuit.layout.board w δ).table.input j = true) :
    ∃ i, U.circuit.group i = input ∧ j = gate i := by
  obtain ⟨i,hi,he⟩ := Board.tuning (B := U.circuit.layout.board w δ) hj
  exact ⟨i,of_decide_eq_true hi,he⟩

def routes (w δ) :
    (U.projection w δ).Routes (U.circuit.layout.board w δ).table whenGate where
  above i hi := by obtain ⟨j,_,rfl⟩ := U.tagged hi;exact gate_ref _
  balance i hi := by
    obtain ⟨j,hj,rfl⟩ := U.tagged hi
    rw [when_gate]
    exact U.balance hj w δ
  pairs i hi := Classical.choice (by
    obtain ⟨j,hj,rfl⟩ := U.tagged hi
    rw [when_gate]
    exact ⟨U.pairing hj w δ⟩)

def trim (w δ ε) := (U.routes w δ).choose ε

def Calibrated (w δ ε : ℚ) (θ : Trim U.circuit.n) :=
  ∀ i : Fin U.circuit.n, U.circuit.group i = input ∨ U.circuit.group i = tape →
    ∀ a b, (U.projection w δ).gradient ((U.circuit.layout.board w δ).apparatus ε θ)
      (gate i) a b (stamp i) = 0

open Filter Topology

theorem installation (h : (U.circuit.layout.board w δ).Valid) :
    ∀ᶠ ε : ℚ in 𝓝 0, (U.circuit.layout.board w δ).table.perturb (U.trim w δ ε) ∧
      (Memory.Table.Slow (memory U.circuit.n) ε → U.Calibrated w δ ε (U.trim w δ ε)) := by
  filter_upwards [(U.routes w δ).calibrated h.fits] with ε he
  refine ⟨he.1,fun hs i hi => ?_⟩
  rcases hi with hi|hi
  · have ht : (U.circuit.layout.board w δ).table.input (gate i) = true := by
      change (U.circuit.layout.board w δ).tune (gate i) = true
      rw [Board.tune,choose_gate]
      exact decide_eq_true hi
    have hh := he.2 hs (gate i) ht
    rw [when_gate] at hh
    exact hh
  exact (U.projection w δ).hidden (h.fits.admissible hs he.1) (gate_ref i) (U.concealed hi w δ)

end Logic.Table
end Competing.Calendar
