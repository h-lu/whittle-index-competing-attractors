module
public import Solutions.Calibration.Equation

/-! All continuation arguments use finite sums and rational
functions on the rationals. No distribution is needed at zero reset. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Function
open scoped Classical
namespace Competing.Memory.Calibration
open Node Mass Birth
variable {m p : ℕ} {i : Ctrl m} {k l : Age p} {A : Hardware m p} {P : Plan m p}
namespace Screen
variable (F : Screen m) {r j : ℕ} {a b : Bool} {q : ℚ}
variable {S : Table m p} {ε : ℚ} {θ : Ctrl m → Tilt p}
open Filter Topology

theorem coef_cont (a r j) (k : Age p) : Continuous (fun ε : ℚ => F.coef (1-64*ε) a r j k) := by
  by_cases h : j ≤ k.val <;> simp only [coef,h,ite_false,ite_true] <;> fun_prop

theorem row_cont (a t) (x : Node m p) : Continuous (fun ε : ℚ => F.row (1-64*ε) a t x) := by
  cases x with
  | slot u w j =>
    simp only [row]
    apply continuous_finsetSum
    intro k _
    by_cases h : j.val ≤ k.val <;> simp only [weight,h,ite_false,ite_true] <;> fun_prop
  | _ => simp only [row];fun_prop

theorem common_cont (S : Table m p) (a t) :
    Continuous (fun ε : ℚ => F.common S ε a t) := by
  simp only [common,basisReset,← basis (uniform m p)]
  have h := F.row_cont (p := p) a t
  fun_prop

theorem drift_cont (S : Table m p) (i b r j) :
    ContinuousAt (fun ε : ℚ => F.drift S ε i b r j) 0 := by
  unfold drift
  apply tendsto_finsetSum
  intro k _
  apply ((F.coef_cont b r j k).continuousAt).mul
  apply continuousAt_const.div
  · fun_prop
  simp

theorem residue_cont (S : Table m p) (i r a b) :
    ContinuousAt (fun ε : ℚ => F.residue S i r ε a b) 0 := by
  unfold residue
  apply tendsto_finsetSum
  intro k _
  have hf := F.common_cont S a (r+(k.val+2))
  have hg := F.drift_cont S i b r (k.val+1)
  exact (show ContinuousAt (fun ε : ℚ => (1-64*ε)^(k.val+2)) 0 by fun_prop).mul
    (hf.continuousAt.mul hg)

theorem residue_zero (S : Table m p) (i r a b) : F.residue S i r 0 a b = 0 := by
  simp [residue,common,basisReset]

namespace Pairing
variable {F} (W : F.Pairing S i r)

theorem factor_cont (a b j) : Continuous (fun ε : ℚ => W.factor ε a b j) :=
  (F.coef_cont ..).mul (F.coef_cont ..)

theorem influence_cont (a b) : Continuous (fun ε : ℚ => W.influence ε a b) := by
  unfold influence
  have h := W.factor_cont a b
  fun_prop

theorem solution_zero (a b) : W.solution 0 a b = 0 := by
  simp [solution,F.residue_zero]

theorem solution_cont (a b) : ContinuousAt (fun ε : ℚ => W.solution ε a b) 0 := by
  unfold solution
  exact ((continuousAt_const.mul (F.residue_cont ..)).neg).div
    (W.influence_cont ..).continuousAt (W.influence_at_zero ..).ne'

theorem correction_cont (k l) : ContinuousAt (fun ε : ℚ => W.correction ε k l) 0 := by
  unfold correction tune
  apply tendsto_finsetSum
  intro a _
  apply tendsto_finsetSum
  intro b _
  by_cases h : k = W.left a <;> by_cases g : l = W.right b <;>
    simp only [h,g,ite_true,ite_false] <;> first | exact W.solution_cont a b | exact tendsto_const_nhds

end Pairing
end Screen
end Competing.Memory.Calibration
