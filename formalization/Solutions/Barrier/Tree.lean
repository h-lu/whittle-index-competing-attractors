module
public import Solutions.Barrier.Minima

/-! A directed tree must pay for the path to its root. For two distinguished
orbits with free entrances from every other orbit this bound is attained. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Function Finset
open scoped Classical
namespace Competing

theorem first_hit_inj {X : Type*} {x z : X} {f : X → X} {n : ℕ}
    (he : f^[n] x = z) (hm : ∀ i, i < n → f^[i] x ≠ z) :
    Set.InjOn (fun i => f^[i] x) ↑(range n) := by
  have hn {i j : ℕ} (hij : i < j) (hj : j < n) (h : f^[i] x = f^[j] x) : False := by
    apply hm (n-j+i) (by omega)
    rw [iterate_add_apply,h,← iterate_add_apply,Nat.sub_add_cancel hj.le,he]
  intro i hi j hj h
  exact le_antisymm (not_lt.mp (fun hl => hn hl (mem_range.mp hi) h.symm))
    (not_lt.mp (fun hl => hn hl (mem_range.mp hj) h))

variable {d : ℕ} {D : Arm d} {q : ℝ} {E F : Orbit d}
namespace Arm

theorem between_self (hD : D.Stochastic) (hP : D.positive) (hE : D.orbit q E) :
    D.between q E E = 0 := by
  obtain ⟨x,hx⟩ := hE.nonempty
  exact (hE.between_eq hE hD hP hx hx).trans (hE.zero hD hP hx hx)

theorem between_le_tree (h : D.finiteChain q) (hD : D.Stochastic)
    (hP : D.positive) (hF : D.orbit q F) (hE : D.orbit q E) :
    D.between q F E ≤ D.tree q E := by
  obtain ⟨S,f,hS,hr,hf,hg,hc⟩ := (tree_min h hD hE).1
  have ht : ∀ k : ℕ, f^[k] F ∈ S := by
    intro k
    induction k with
    | zero => exact (hS F).mpr hF
    | succ k ih => rw [iterate_succ_apply']; exact (hg _ ih).1
  have hh := (hg F (ht 0)).2
  let n := Nat.find hh
  have he : f^[n] F = E := Nat.find_spec hh
  let v := fun k : ℕ => D.between q F (f^[k] F)
  let g := fun i => D.arc q i (f i)
  have hb (k : ℕ) : v (k+1) - v k ≤ g (f^[k] F) := by
    have ho := (hS _).mp (ht k)
    unfold v g
    rw [ho.arc_eq hD hP,iterate_succ_apply']
    exact sub_le_iff_le_add'.mpr (between_triangle hD hP hF ho ((hS _).mp (hg _ (ht k)).1))
  have hi := first_hit_inj he (fun i hi => Nat.find_min hh hi)
  have hs : (range n).image (fun k => f^[k] F) ⊆ S := by
    intro i h
    obtain ⟨k,_,rfl⟩ := mem_image.mp h
    exact ht k
  rw [hc,tree_full hr hf]
  calc
    _ = ∑ k ∈ range n, (v (k+1)-v k) := by
      rw [sum_range_sub]
      simp only [v,he,iterate_zero_apply,between_self hD hP hF,sub_zero]
    _ ≤ ∑ i ∈ (range n).image (fun k => f^[k] F), g i := by
      rw [sum_image hi]
      exact sum_le_sum fun i _ => hb i
    _ ≤ ∑ i ∈ S, g i := by
      refine sum_le_sum_of_subset_of_nonneg hs fun i hi _ => ?_
      rw [show g i = _ from ((hS _).mp hi).arc_eq hD hP (f i)]
      exact between_nonneg hD hP ..

theorem tree_eq_between (h : D.finiteChain q) (hD : D.Stochastic)
    (hP : D.positive) (hF : D.orbit q F) (hE : D.orbit q E)
    (hz : ∀ i, D.orbit q i → D.between q i E = 0 ∨ D.between q i F = 0) :
    D.tree q E = D.between q F E := by
  refine le_antisymm ?_ (between_le_tree h hD hP hF hE)
  let g := fun i => if i = F ∨ D.between q i E = 0 then E else F
  let S := (h.orbits hD).toFinset
  have hs (i) : i ∈ S ↔ D.orbit q i := (h.orbits hD).mem_toFinset
  have hm := (hs _).mpr hF
  have hn := (hs _).mpr hE
  have ge : g E = E := by simp [g,between_self hD hP hE]
  have gf : g F = E := by simp [g]
  refine (tree_min h hD hE).2 ⟨S,g,hs,hn,ge,?_,?_⟩
  · intro i _
    refine ⟨?_,2,?_⟩
    · unfold g; split <;> assumption
    change g (g i) = E
    by_cases hi : i = F ∨ D.between q i E = 0
    · rw [show g i = E from ite_eq_left hi,ge]
    rw [show g i = F from ite_eq_right hi,gf]
  rw [tree_full hn ge,sum_eq_single_of_mem _ hm]
  · rw [gf,hF.arc_eq hD hP]
  intro i hi hi'
  have ho := (hs _).mp hi
  rw [ho.arc_eq hD hP]
  rcases hz i ho with hf|hf
  · simp [g,hf]
  by_cases he : D.between q i E = 0 <;> simp [g,he,hi',hf]

end Arm

theorem Candidate.twoMinima.equal {C : Construction d} (h : twoMinima C)
    (hg : C.arm.good) (ha : C.entrances) (hq : q ∈ C.I.closed) :
    C.B₀ q = C.B₁ q := by
  obtain ⟨hf,_,_,he,hh,_,_,hm⟩ := h q hq
  have h1 := (hm _).mpr (Or.inl rfl)
  have h2 := (hm _).mpr (Or.inr rfl)
  have ht := (sub_eq_zero.mp h1.2).trans (sub_eq_zero.mp h2.2).symm
  exact (Arm.tree_eq_between hf hg.1 hg.pos he hh.1
    (fun i hi => (ha q hq i hi).symm)).symm.trans
      (ht.symm.trans (Arm.tree_eq_between hf hg.1 hg.pos hh.1 he (ha q hq)))

end Competing
