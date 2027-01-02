module
public import Solutions.Logic.Pair
public import Solutions.Atlas.Transfer

/-! The two marker choices and finitely many logical choices
suffice on the entire quota interval. Apply the anchor theorem
including the terminating rational-record search. -/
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
  (R : Scene U.circuit.layout w δ ε θ v q)


theorem cases_mark (t) :
    ∃ j, triple (middle δ R.β) j = R.mark t := by
  have h := R.levels U.response t
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at h
  exact triple_mem h

theorem logical (hg : U.Gains) (hd : U.P.Decays) (hh : R.Live t) :
    ∃ k, ∀ x ∈ R.S, R.act x t = U.portrait (R.mark t) (R.budget t) k :=
  (flow R hh).portrait hg hd (possible R t) (fun _ hx =>
    R.inp_avg U.response U.pure hx hh) (no_conflict R hh)

theorem inventory (hg : U.Gains) (hd : U.P.Decays)
    (w δ ε θ v q) : U.circuit.inventory w δ ε θ v q := by
  let β := (U.circuit.rig w δ ε θ).β q
  let f (a : Option Bool × Option Bool × Flags) :=
    U.portrait (triple (middle δ β) a.1)
      (1/2-β/w+triple (middle δ β) a.2.1/1000000) a.2.2
  refine ⟨Set.range f,Set.finite_range _,fun R t hh => ?_⟩
  obtain ⟨k,hk⟩ := logical R hg hd hh
  obtain ⟨i,hi⟩ := cases_mark R t
  obtain ⟨j,hj⟩ := cases_mark R (t+half U.circuit.n)
  refine ⟨_,⟨(i,j,k),rfl⟩,fun x hx => ?_⟩
  rw [hk x hx,Scene.budget,← hi,← hj]

theorem dynamics {κ : ℚ} {T : SetUp U.circuit.n}
    (hg : U.Gains) (hd : U.P.Decays)
    (hw : Kick.Tuned U.circuit.layout w κ δ)
    (ht : U.circuit.Config lit w δ ε θ T) :
    Candidate.transferDynamics (U.circuit.model lit w δ ε θ T) := by
  apply ht.family.anchor.dynamics ht.regions
  · intro q hq
    exact (inventory hg hd w δ ε θ (U.circuit.values lit w δ ε) q).finite
      U.response U.pure U.local_control hw ht.built (ht.range q hq)
  intro q hq x
  change _ ↔ simplex x ∧ _^[T.L] x = x
  rw [ht.period_eq]
  exact (inventory hg hd w δ ε θ (U.circuit.values lit w δ ε) q).characterize
    U.response U.pure U.local_control hw ht.built (ht.range q hq) x

end Table
end Competing.Calendar.Logic
