module
public import Solutions.Delay.Paths

/-! Finite rational sampling as expectations on tests. Couplings use
a genuine joint law. A support predicate records pathwise properties. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset
open scoped Classical
namespace Competing.Memory.Mass
variable {X Y Z : Type}

def bind (u : Mass X) (f : X → Mass Y) : Mass Y where
  toFun h := u (fun x => f x h)
  map_add' a b := by
    simp only [map_add,← Pi.add_def]
  map_smul' a b := by
    simp only [map_smul,← Pi.smul_def];rfl

@[simp] theorem bind_apply (u : Mass X) (f : X → Mass Y) (h : Y → ℚ) :
    bind u f h = u (fun x => f x h) := rfl

theorem bind_prob {u : Mass X} {f : X → Mass Y} (hu : prob u) (hf : ∀ x, prob (f x)) :
    prob (bind u f) := by
  refine ⟨fun h hh => hu.1 _ (fun x => (hf x).1 h hh),?_⟩
  simp only [bind_apply,(hf _).2,hu.2]

theorem push_comp (u : Mass X) (f : X → Y) (g : Y → Z) :
    push (push u f) g = push u (g ∘ f) := by ext; rfl

theorem push_first {u : Mass X} {f : X → Mass Y} [Fintype Y] (hf : ∀ x, prob (f x)) :
    push (bind u (fun x => push (f x) (Prod.mk x))) Prod.fst = u := by
  ext h
  simp only [push_apply,bind_apply,Function.comp_def,prob_const (hf _)]

section finite
variable [Fintype X]

def flat (X : Type) [Fintype X] : Mass X := weights (fun _ => 1/(Fintype.card X:ℚ))

theorem flat_eval (f : X → ℚ) : flat X f = (∑ x, f x) / (Fintype.card X:ℚ) := by
  simp only [flat,weights_apply,← mul_sum]
  ring

theorem flat_prob (X : Type) [Fintype X] [Nonempty X] : prob (flat X) := by
  have h : 0 < (Fintype.card X:ℚ) := Nat.cast_pos.mpr Fintype.card_pos
  refine ⟨fun f hf => ?_,?_⟩
  · rw [flat_eval]
    exact div_nonneg (sum_nonneg (fun x _ => hf x)) h.le
  simp [flat_eval,h.ne']

theorem flat_equiv (e : X ≃ X) (f : X → ℚ) : flat X (fun x => f (e x)) = flat X f := by
  rw [flat_eval,flat_eval,e.sum_comp]

end finite

theorem eval_add (u : Mass X) (f g : X → ℚ) :
    u (fun x => f x + g x) = u f + u g := map_add u f g

theorem eval_mul (u : Mass X) (a : ℚ) (f : X → ℚ) :
    u (fun x => a * f x) = a * u f := map_smul u a f

theorem eval_sum (u : Mass X) {I : Type} (s : Finset I) (f : I → X → ℚ) :
    u (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, u (f i) := by
  rw [← map_sum]
  exact congrArg u (funext fun x => (Finset.sum_apply x s f).symm)

def on (u : Mass X) (P : X → Prop) : Prop := ∀ x, 0 < coeff u x → P x

theorem push_on {P : X → Prop} {u : Mass X} {Q : Y → Prop} {f : X → Y}
    [Fintype X] (hu : on u P) (hp : prob u) (h : ∀ x, P x → Q (f x)) :
    on (push u f) Q := by
  intro y hy
  by_contra hq
  have hz (x) : coeff u x * (flag y ∘ f) x = 0 := by
    by_cases he : y = f x
    · rw [show coeff u x = 0 from le_antisymm (le_of_not_gt fun he' =>
        hq (he.symm ▸ h _ (hu x he'))) (plus_coeff hp.1 x),zero_mul]
    simp [flag,he]
  rw [coeff,push_apply,← basis] at hy
  simp only [hz,sum_const_zero,lt_self_iff_false] at hy

theorem bind_on {u : Mass X} {f : X → Mass Y} {P : Y → Prop}
    (hf : ∀ x, on (f x) P) (hp : ∀ x, prob (f x)) : on (bind u f) P := by
  intro y hy
  by_contra h
  have ht (x) : f x (flag y) = 0 := le_antisymm
    (le_of_not_gt fun hh => h (hf x y hh)) (plus_coeff (hp x).1 y)
  rw [coeff,bind_apply] at hy
  simp only [ht,show (fun _ : X => (0:ℚ)) = 0 from rfl,map_zero,lt_self_iff_false] at hy

theorem push_all [Fintype X] {u : Mass X} {P : Y → Prop} {f : X → Y}
    (hu : prob u) (h : ∀ x, P (f x)) : on (push u f) P :=
  push_on (P := fun _ => True) (fun _ _ => trivial) hu (fun x _ => h x)

end Competing.Memory.Mass
