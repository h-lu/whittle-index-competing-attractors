module
public import Solutions.Coupling.Ends

/-! The first upward test in a set of phases is a stopping event of the actual draw filtration. Before that date no other designated test has succeeded. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Function
open scoped Classical
namespace Competing

open Memory Memory.Node Colony
open Background
namespace Empirical
variable {m p N K t u : ℕ} {P : Plan m p}

variable {b : Budget} {η : ℝ}

open Calendar Island Attempt
variable {n d a s l : ℕ} {F : Finset ℕ} {Q : Plan (2*n) (memory n)}
  {z : Film (2*n) (memory n) N}

structure Spot (P : Plan (2*n) (memory n)) (F : Finset ℕ) (a K d t : ℕ)
    (z : Film (2*n) (memory n) N) : Prop where
  phase : d ∈ F
  first : Attempt.first P d a false K t z
  none : ¬Attempt.any P F a t K z

theorem earliest (h : Noise.alarm Q (Colony.residue n d) a s false K z) :
    ∃ t, t < s ∧ Attempt.first Q d a false K t z := by
  refine ⟨Nat.find h,(Nat.find_spec h).2.1,(Nat.find_spec h).1,(Nat.find_spec h).2.2.1,
    (Nat.find_spec h).2.2.2,?_⟩
  rintro ⟨u,hu,hv,hr,hx⟩
  exact Nat.find_min h hv ⟨hu,hv.trans (Nat.find_spec h).2.1,hr,hx⟩

theorem spotted : Attempt.any Q F a s K z ↔ ∃ t, t < s ∧ ∃ d, Spot Q F a K d t z := by
  constructor
  · intro hx
    let p := fun t => t < s ∧ ∃ d ∈ F, Attempt.first Q d a false K t z
    have hp : ∃ t, p t := by
      obtain ⟨d,hd,he⟩ := hx
      obtain ⟨t,ht,hf⟩ := earliest he
      exact ⟨t,ht,d,hd,hf⟩
    obtain ⟨ht,d,hd,hf⟩ := Nat.find_spec hp
    refine ⟨_,ht,d,hd,hf,?_⟩
    rintro ⟨j,hj,he⟩
    obtain ⟨t,hl,hf⟩ := earliest he
    exact Nat.find_min hp hl ⟨hl.trans ht,j,hj,hf⟩
  rintro ⟨t,ht,d,hd,hf,_⟩
  exact ⟨d,hd,t,hf.1,ht,hf.2.1,hf.2.2.1⟩

theorem Spot.early (h : Spot Q F a K d t z) (hs : s ≤ t) {j} (hj : j ∈ F) :
    ¬Noise.alarm Q (Colony.residue n j) a s false K z := by
  rintro ⟨u,hu,hl,hf,hx⟩
  exact h.none ⟨j,hj,u,hu,hl.trans_le hs,hf,hx⟩

theorem Spot.seen :
    Chance.past t (Spot (N := N) Q F a K d t) := by
  intro z w h
  have he (j : ℕ) := Noise.timed (P := Q) (K := K) (R := Colony.residue n j)
    (a := a) (init := false) h
  have hs : Attempt.first Q d a false K t z ↔ Attempt.first Q d a false K t w := by
    unfold Attempt.first
    have hx : probe Q d a false K z t = probe Q d a false K w t := Colony.seen _ _ _ _ h
    rw [he,hx]
  have hh : Attempt.any Q F a t K z ↔ Attempt.any Q F a t K w :=
    exists_congr fun j => and_congr_right fun _ => iff_of_eq (he j)
  apply propext
  exact ⟨fun h' => ⟨h'.phase,hs.mp h'.first,mt hh.mpr h'.none⟩,
    fun h' => ⟨h'.phase,hs.mpr h'.first,mt hh.mp h'.none⟩⟩

theorem Spot.unique {i} (h : Spot Q F a K d t z) (g : Spot Q F a K i s z)
    (hf : F ⊆ range (period n)) : t = s ∧ d = i := by
  have he : t = s := by
    apply le_antisymm
    · exact le_of_not_gt fun hv => h.none ⟨i,g.phase,s,g.first.1,hv,g.first.2.1,g.first.2.2.1⟩
    exact le_of_not_gt fun hv => g.none ⟨d,h.phase,t,h.first.1,hv,h.first.2.1,h.first.2.2.1⟩
  subst s
  exact ⟨rfl,(h.first.2.1.symm.trans g.first.2.1).eq_of_lt_of_lt
    (mem_range.mp (hf h.phase)) (mem_range.mp (hf g.phase))⟩

end Empirical
end Competing
