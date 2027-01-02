module
public import Candidates.Transfer
public import Solutions.Recurrence.Mesh

/-! Closure rules for the exact finite closed-cone format of Proposition 4.3. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset
namespace Competing.Candidate.coneLinear
variable {d : ℕ} {f g : V d → ℝ}

theorem make {I : Type} [Fintype I] (N : I → List (V d)) (a : I → V d)
    (h : ∀ x, ∃ i, ∀ v ∈ N i, 0 ≤ dot v x)
    (he : ∀ i x, (∀ v ∈ N i, 0 ≤ dot v x) → f x = dot (a i) x) : coneLinear f := by
  let e := Fintype.equivFin I
  refine ⟨_,N ∘ e.symm,a ∘ e.symm,fun x => ?_,fun i => he _⟩
  obtain ⟨i,hi⟩ := h x
  exact ⟨e i,by simpa using hi⟩

theorem linear (v : V d) : coneLinear (fun x => dot v x) :=
  ⟨1,fun _ => [],fun _ => v,fun _ => ⟨0,by simp⟩,fun _ _ _ => rfl⟩

theorem zero : coneLinear (fun _ : V d => (0:ℝ)) := by
  simpa [dot] using linear (0:V d)

theorem coord (i : State d) : coneLinear (fun x : V d => x i) := by
  simpa using linear (e i)

theorem add (h : coneLinear f) (l : coneLinear g) : coneLinear (fun x => f x + g x) := by
  obtain ⟨k,N,a,hN,ha⟩ := h
  obtain ⟨m,M,b,hM,hb⟩ := l
  apply make (fun p : Fin k × Fin m => N p.1 ++ M p.2) (fun p => a p.1 + b p.2)
  · intro x
    obtain ⟨i,hi⟩ := hN x
    obtain ⟨j,hj⟩ := hM x
    exact ⟨(i,j),fun v hv => (List.mem_append.mp hv).elim (hi v) (hj v)⟩
  · rintro ⟨i,j⟩ x hx
    rw [ha i x fun v hv => hx v (List.mem_append_left _ hv),
      hb j x fun v hv => hx v (List.mem_append_right _ hv)]
    simp only [dot,PiLp.add_apply,add_mul,sum_add_distrib]

theorem mul (h : coneLinear f) (b : ℝ) : coneLinear (fun x => f x * b) := by
  obtain ⟨k,N,a,hN,ha⟩ := h
  refine ⟨k,N,fun i => b • a i,hN,fun i x hx => ?_⟩
  dsimp only
  rw [ha i x hx,dot_comm (b • _),dot_smul,dot_comm,mul_comm]

theorem neg (h : coneLinear f) : coneLinear (fun x => -f x) := by
  simpa using h.mul (-1)

theorem sub (h : coneLinear f) (l : coneLinear g) : coneLinear (fun x => f x - g x) :=
  by simpa only [sub_eq_add_neg] using h.add l.neg

theorem sum {I : Type} (s : Finset I) (a : I → V d → ℝ) (h : ∀ i, coneLinear (a i)) :
    coneLinear (fun x => ∑ i ∈ s, a i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (zero (d := d))
  | @insert i s hi ih => simp only [sum_insert hi]; exact (h i).add ih

theorem positive (h : coneLinear f) : coneLinear (fun x => max (f x) 0) := by
  obtain ⟨k,N,a,hN,ha⟩ := h
  apply make (fun p : Fin k × Bool => (if p.2 then a p.1 else -a p.1) :: N p.1)
    (fun p => if p.2 then a p.1 else 0)
  · intro x
    obtain ⟨i,hi⟩ := hN x
    rcases le_total 0 (dot (a i) x) with h|h
    · exact ⟨(i,true),by simpa using And.intro h hi⟩
    · have hn : 0 ≤ dot (-a i) x := by simpa [dot] using h
      exact ⟨(i,false),by simpa using And.intro hn hi⟩
  · rintro ⟨i,b⟩ x h
    simp only [List.forall_mem_cons] at h
    rw [ha _ _ h.2]
    cases b
    · have hn : dot (a i) x ≤ 0 := by simpa [dot] using h.1
      rw [max_eq_right hn]
      simp [dot]
    · exact max_eq_left h.1

end Competing.Candidate.coneLinear
