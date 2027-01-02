module
public import Solutions.Calibration.Continuity

/-! A common rational neighborhood is sufficient for all the
flips and all four ordered entries. Only the left lags are flipped. -/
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
namespace Pairing
variable {F} (W : F.Pairing S i r) {X : Bool → Bool → ℚ}
open Filter Topology

theorem norm_zero (k) : normRow (W.correction 0) k = 0 := by
  simp [normRow,correction,tune,W.solution_zero]

theorem norm_cont (k) : ContinuousAt (fun ε : ℚ => normRow (W.correction ε) k) 0 := by
  unfold normRow
  exact tendsto_finsetSum _ (fun l _ => (W.correction_cont k l).abs)

theorem within (k) : ∀ᶠ ε : ℚ in 𝓝 0,
    normRow (W.correction ε) k ≤ |S.line i k| := by
  by_cases h : k ∈ Set.range W.left
  · have hp : normRow (W.correction 0) k < |S.line i k| := by
      rw [W.norm_zero];exact abs_pos.mpr (W.send _ (Or.inl h)).ne
    exact ((W.norm_cont k).eventually (gt_mem_nhds hp)).mono fun _ h => h.le
  exact Eventually.of_forall fun _ => by simp [normRow,correction,W.off _ h]

theorem near : ∀ᶠ ε : ℚ in 𝓝 0,
    (∀ k, W.correction ε k k = 0 ∧ normRow (W.correction ε) k ≤ |S.line i k|) ∧
    (∀ a b, 0 < W.influence ε a b) := by
  rw [eventually_and, Filter.eventually_all,Filter.eventually_all]
  refine ⟨fun k => (W.within k).mono fun _ ht => ⟨W.diagonal ..,ht⟩,?_⟩
  exact fun a => Filter.eventually_all.mpr fun b =>
    (W.influence_cont a b).continuousAt.eventually (lt_mem_nhds (W.influence_at_zero a b))

end Pairing

open Filter Topology

structure Routes (S : Table m p) (time : Ctrl m → ℕ) where
  above : ∀ i, S.input i = true → ref i = true
  balance : ∀ i, S.input i = true → F.balanced S i (time i)
  pairs : ∀ i, S.input i = true → F.Pairing S i (time i)

namespace Routes
variable {F} {time : Ctrl m → ℕ} (R : F.Routes S time)

def choose (ε : ℚ) (i : Ctrl m) : Tilt p :=
  if h : S.input i then (R.pairs i h).correction ε else 0

theorem calibrated (hf : S.Fits) : ∀ᶠ ε : ℚ in 𝓝 0, S.perturb (R.choose ε) ∧
    (Table.Slow p ε → ∀ i, S.input i = true → ∀ a b,
      F.gradient (S.make ε (R.choose ε)).device i a b (time i) = 0) := by
  have h := Filter.eventually_all.mpr (fun i : {i // S.input i = true} =>
    (R.pairs i.val i.property).near)
  filter_upwards [h] with ε he
  have ht : S.perturb (R.choose ε) := by
    intro i hi
    rw [choose,dite_eq_left hi]
    exact (he ⟨i,hi⟩).1
  refine ⟨ht,fun hs i hi => ?_⟩
  have hu : (S.make ε (R.choose ε)).tune i = some ((R.pairs i hi).correction ε) := by
    simp [Table.make,choose,hi]
  exact (R.pairs i hi).solve (hf.admissible hs ht) (R.above i hi)
    (R.balance i hi) hu (he ⟨i,hi⟩).2

end Routes
end Screen
end Competing.Memory.Calibration
