module
public import Solutions.Colony.Transport

/-! Transfer equalities for all observed histories through a finite
horizon using the next-date formula. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Function
open scoped Classical
namespace Competing

open Memory Memory.Node
namespace Colony
variable {m p N K L t u : ℕ}

abbrev Path (m p N : ℕ) := ℕ → Row m p N

variable {P : Plan m p} (h : P.Admissible) {x y : Row m p N}

def after (F : Path m p N → ℝ) (t : ℕ) (a : Rule m p N) (u : Path m p N) :=
  (next h (u t) (a t (u t))).E (fun z => F (update u (t+1) z))

theorem shorter {F : Path m p N → ℝ} (hf : Chance.past (t+2) F) (a : Rule m p N) :
    Chance.past (t+1) (after h F t a) := by
  intro u v hu
  unfold after
  rw [hu t (by omega)]
  apply Chance.congr
  intro z
  apply hf
  intro i hi
  by_cases he : i = t+1
  · subst i;simp
  rw [update_of_ne he,update_of_ne he,hu i (by omega)]

theorem condition {F : Path m p N → ℝ} (hf : Chance.past (t+2) F)
    (a : Rule m p N) (x : Row m p N) (hu : t < u) :
    (reel h N u).E (fun z => F (showAt P a x z)) =
    (reel h N u).E (fun z => after h F t a (showAt P a x z)) := by
  let G := fun (z : Film m p N) (y : Row m p N) => F (update (showAt P a x z) (t+1) y)
  have hg (y) : Chance.past t (fun z => G z y) := by
    intro z w he
    refine hf fun i hi => ?_
    by_cases h' : i = t+1
    · subst i;simp
    rw [update_of_ne h',update_of_ne h']
    exact seen P a x i (fun j hj => he j (by omega))
  refine Eq.trans ?_ (tomorrow h a x hg hu)
  apply Chance.congr
  intro z
  simp only [update_eq_self]

theorem histories {R : ℕ → Row m p N → Row m p N → Prop} {a b : Rule m p N}
    (hi : R 0 x y) (ht : t ≤ u)
    (hs : ∀ i v w, R i v w → Chance.Link (R (i+1)) (next h v (a i v)) (next h w (b i w)))
    {F G : Path m p N → ℝ} (hf : Chance.past (t+1) F) (hg : Chance.past (t+1) G)
    (he : ∀ v w, (∀ i, i ≤ t → R i (v i) (w i)) → F v = G w) :
    (reel h N u).E (fun z => F (showAt P a x z)) =
    (reel h N u).E (fun z => G (showAt P b y z)) := by
  induction t generalizing F G with
  | zero =>
    refine Chance.congr _ fun z => he _ _ fun i h' => ?_
    rw [Nat.eq_zero_of_le_zero h'];exact hi
  | succ t ih =>
    rw [condition h hf _ _ ht,condition h hg _ _ ht]
    apply ih (by omega) (shorter h hf a) (shorter h hg b)
    intro v w hw
    refine hs _ _ _ (hw t le_rfl) _ _ (fun r s hrs => he _ _ fun i hi => ?_)
    by_cases hi' : i = t+1
    · subst i;simpa using hrs
    rw [update_of_ne hi',update_of_ne hi']
    exact hw _ (by omega)

end Colony
end Competing
