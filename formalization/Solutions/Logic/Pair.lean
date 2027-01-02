module
public import Solutions.Logic.Portrait

/-! Connect the compact component to the actual table. Resolve
the cross input by treating the two sides together. -/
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


theorem flow (hh : R.Live t) :
    Flow U (R.mark t) R.F R.S (fun x => R.act x t) := by
  refine ⟨R.comp,fun x _ b => R.act_unit x t b,R.act_cont t,?_,?_⟩
  · intro x hx
    obtain ⟨y,_,hy⟩ := R.update U.response U.pure U.local_control hx hh
    refine ⟨R.act y (t+half U.circuit.n),fun b hb => ?_⟩
    rw [← U.equation]
    exact hy b hb
  intro x hx
  obtain ⟨s,hs,he⟩ := lateDate U.circuit.n t (settledDay U.circuit.n w)
  obtain ⟨z,hz,hz'⟩ := R.align_act hx he.symm
  rw [← hz']
  exact R.alarm_bound U.response hz hs ((R.live_iff he).mpr hh)

theorem possible (t) : R.mark t ≤ 1/2 ∨ R.mark t = 1 := by
  have h := R.levels U.response t
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at h
  rcases h with h|h|h
  · exact Or.inl (by rw [h];norm_num)
  · exact Or.inl (h.trans_le R.mid_range.2)
  exact Or.inr h

theorem power_level (ht : R.Side t) :
    ∃ p, Power p ∧ (R.mark t = 1 → p = 1) ∧ ∀ x ∈ R.S, R.act x t power = p := by
  by_cases h : R.Live t
  · exact (flow R h).level (possible R t)
  exact ⟨0,Or.inl rfl,fun he => (h (R.mark_live.mpr (by rw [he];norm_num))).elim,
    fun x hx => by rw [R.off hx ht h];rfl⟩

theorem clash (hh : R.Live t) (hx : x ∈ R.S) :
    ∃ u ∈ R.S, R.act (R.F x) t conflict = read (8*R.act x t power +
      8*R.act u (t+half U.circuit.n) power - 14) := by
  obtain ⟨u,hu,he⟩ := R.update U.response U.pure U.local_control hx hh
  refine ⟨u,hu,?_⟩
  rw [he conflict (by change (conflict : Gate Y) ≠ input;simp),U.equation,eqn]

theorem exclude (hh : R.Live t) (hx : x ∈ R.S) (hu : u ∈ R.S)
    (hp : R.act x t power = 1) : R.act u (t+half U.circuit.n) power ≠ 1 := by
  intro hp'
  have hs := R.side_mod (R.side hh) (pair_shift ..)
  obtain ⟨p,_,_,hz⟩ := power_level R hs
  obtain ⟨y,hy,he⟩ := clash R hh hx
  rw [hp,hz y hy,← hz u hu,hp',read_one (by norm_num)] at he
  have hl : R.act (R.F x) t conflict < 6/10 :=
    ((flow R hh).clear_alarm _ (R.comp.maps hx)).2
  linarith

theorem no_conflict (hh : R.Live t) : ∀ x ∈ R.S, R.act x t conflict = 0 := by
  have hs := R.side_mod (R.side hh) (pair_shift ..)
  obtain ⟨p,hp,_,hz⟩ := power_level R (R.side hh)
  obtain ⟨r,hr,_,hk⟩ := power_level R hs
  intro x hx
  obtain ⟨u,hu,rfl⟩ := R.comp.onto hx
  obtain ⟨y,hy,he⟩ := clash R hh hu
  rw [he,hz u hu,hk y hy]
  apply read_zero
  by_cases h : p = 1
  · have h' : r ≠ 1 := fun he => exclude R hh hu hy ((hz u hu).trans h) ((hk y hy).trans he)
    linarith [hr.small h']
  linarith [hp.small h,hr.unit.2]

end Table
end Competing.Calendar.Logic
