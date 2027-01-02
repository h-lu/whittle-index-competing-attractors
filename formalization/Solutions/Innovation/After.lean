module
public import Solutions.Innovation.Law
public import Solutions.Chance.Given
public import Solutions.Coupling.Spot

/-! The post-exit process has the same adaptive law. Conditioning uses only the first designated crossing before the cutoff. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Function
open scoped Classical
namespace Competing

open Memory Memory.Node Colony
open Empirical
namespace Innovation
variable {m p N K t u : ℕ} {P : Plan m p}

variable {b : Budget} {η : ℝ}

variable {Ω : Type} {T : ℕ} {μ : Chance Ω} {h : P.Admissible} {X : Ω → ℕ → Row m p b.N}

variable {x : Row m p b.N} {s W : ℕ}
  {E : Film m p b.N → Prop} {τ : Film m p b.N → ℕ}

def after (P : Plan m p) (b : Budget) (x : Row m p b.N)
    (τ : Film m p b.N → ℕ) (z : Film m p b.N) := Chance.shift (τ z) (actual P b x z)

open Chance in
theorem stopped (ht : Stop E τ s) (hw : s+W ≤ T) (hp : 0 < (reel h b.N T).pr E) :
    Law h b (given hp) W (after P b x τ) := by
  intro i hi G hg
  rw [ht.split hp,ht.split hp]
  congr 1
  apply sum_congr rfl
  intro j hj
  have hj' := mem_range.mp hj
  let D := fun z y => ind (E z ∧ τ z = j) * G z y
  have hd (y) : past (j+i) (fun z => D z y) := by
    intro z w he
    have e : (E z ∧ τ z = j) = (E w ∧ τ w = j) := ht.seen j hj' fun k hk => he k (by omega)
    dsimp only [D];rw [e]
    by_cases hy : E w ∧ τ w = j
    · have hx := e.symm ▸ hy
      rw [hg z w (fun k hk => ?_)]
      simp only [after,shift,hx.2,hy.2]
      exact Colony.seen _ _ _ _ fun l hl => he l (by omega)
    rw [no hy,zero_mul,zero_mul]
  refine Eq.trans ?_ ((tomorrow h (active b.K) x hd (show j+i < T by omega)).trans ?_)
  · apply Chance.congr
    intro z
    dsimp only [D,after,shift,actual]
    by_cases hz : E z ∧ τ z = j
    · rw [hz.2,← add_assoc]
    rw [no hz,zero_mul,zero_mul]
  apply Chance.congr
  intro z
  dsimp only [D,after,shift,actual,active]
  rw [Chance.mul]
  by_cases hz : E z ∧ τ z = j
  · rw [hz.2]
  rw [no hz,zero_mul,zero_mul]

open Calendar Island Attempt
variable {n a d : ℕ} {F : Finset ℕ} {Q : Plan (2*n) (memory n)}

def date (Q : Plan (2*n) (memory n)) (F : Finset ℕ) (a s K : ℕ)
    (z : Film (2*n) (memory n) N) :=
  if e : Attempt.any Q F a s K z then Nat.find (spotted.mp e) else s

theorem date_spec {z : Film (2*n) (memory n) N} (e : Attempt.any Q F a s K z) :
    date Q F a s K z < s ∧ ∃ d, Spot Q F a K d (date Q F a s K z) z := by
  rw [date,dite_eq_left e];exact Nat.find_spec (spotted.mp e)

theorem date_stop (hf : F ⊆ range (period n)) :
    Chance.Stop (Attempt.any (N := N) Q F a s K) (date Q F a s K) s := by
  refine ⟨fun _ he => (date_spec he).1,?_⟩
  intro i hi z w he
  have ht (v : Film (2*n) (memory n) N) :
      (Attempt.any Q F a s K v ∧ date Q F a s K v = i) ↔ ∃ j, Spot Q F a K j i v := by
    constructor
    · rintro ⟨ha,hh⟩
      rw [← hh];exact (date_spec ha).2
    intro hv
    have ha := spotted.mpr ⟨i,hi,hv⟩
    obtain ⟨j,hj⟩ := hv
    obtain ⟨k,hk⟩ := (date_spec ha).2
    exact ⟨ha,(hk.unique hj hf).1⟩
  apply propext
  dsimp only
  rw [ht,ht]
  exact exists_congr fun j => iff_of_eq (Spot.seen he)

end Innovation
end Competing
