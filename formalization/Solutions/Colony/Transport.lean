module
public import Solutions.Colony.Matched

/-! The permutation is selected from the present observations before
drawing the next independent date. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Function
open scoped Classical
namespace Competing

open Memory Memory.Node
namespace Colony
variable {m p N K L t u : ℕ}

variable {x y : Row m p N} {R : ℕ → Prop} {e : Equiv.Perm (Fin N)}
    {P : Plan m p} (h : P.Admissible)

def Paired (R : ℕ → Prop) (t : ℕ) (x y : Row m p N) := ∃ e, Pairs R t x y e

theorem Paired.iff (hp : Paired R t x y) (hk : K + L = N) :
    R t ∧ rise x K ↔ R t ∧ fall y L :=
  and_congr_right fun ht => hp.choose_spec.opposite ht hk

theorem Paired.step (hc : Consistent P R) (hp : Paired R t x y) (hk : K + L = N) (a : ℕ) :
    Chance.Link (Paired R (t+1))
      (next h x (policy R a false K t x)) (next h y (policy R a true L t y)) := by
  obtain ⟨d,hd,hv⟩ := hp.choose_spec.choices a hk
  let f := policy R a false K t x
  let g := policy R a true L t y
  have hz (i) := (hd i).step h hc (hv i)
  have hu := Chance.Link.batch (U := fun _ : Fin N => Mirror R (t+1))
    (M := fun i => kernel h (f i) (x i))
    (V := fun i => kernel h (g (d i)) (y (d i))) hz
  have hw := Chance.batch_reindex (fun i => kernel h (g i) (y i)) d.symm
  intro F G he
  refine (hu F (fun v => G (fun i => v (d.symm i))) (fun u v huv => he _ _ ⟨d,
    fun i => by dsimp only;rw [d.symm_apply_apply];exact huv i⟩)).trans ?_
  simp only [Equiv.symm_symm] at hw
  rw [← hw,Chance.E_map]
  simp only [Equiv.apply_symm_apply,next,g]

theorem Paired.initial (R : ℕ → Prop) (t : ℕ) (b : Bool) :
    Paired R t (fun _ : Fin N => (pool b : Node m p)) (fun _ => pool (!b)) :=
  ⟨Equiv.refl _,fun _ => .free b⟩

end Colony
end Competing
