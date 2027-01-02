module
public import Solutions.Chance.Batch

/-! Transpose the finite columns into independent date draws, and split
independent factors before looking at any event. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Function
open scoped Classical
namespace Competing
namespace Chance
variable {X Y Z I J : Type}

theorem pair [Fintype I] (μ : I → Chance X) (ν : I → Chance Y) (g : I → X → Y → Z) :
    (batch μ).bind (fun x => (batch ν).map fun y i => g i (x i) (y i)) =
    batch (fun i => (μ i).bind fun x => (ν i).map (g i x)) := by
  have he (x : I → X) := batch_map ν (fun i => g i (x i))
  simp_rw [he]
  exact batch_bind μ (fun i x => (ν i).map (g i x))

variable [DecidableEq I]

theorem transpose [Fintype J] (μ : I → J → Chance X) (s : Finset I) (x : I → J → X) :
    (over (fun i => batch (μ i)) s x).map (fun w j i => w i j) =
    batch (fun j => over (fun i => μ i j) s (fun i => x i j)) := by
  induction s using Finset.induction_on with
  | empty => simp only [empty,batch_pure];rfl
  | @insert i s hi ih =>
    let p := over (fun i => batch (μ i)) s x
    have hz (z : J → X) (y : I → J → X) (j : J) :
        (fun l => update y i z l j) = update (fun l => y l j) i (z j) := by
      ext l;by_cases hl : l = i <;> simp [hl]
    simp only [insert _ _ _ hi,put]
    rw [← pair (μ i) (fun j => over (fun l => μ l j) s (fun l => x l j))
      (fun _ z (y : I → X) => update y i z),← ih]
    ext f
    simp only [E_bind,E_map]
    exact congr _ fun z => p.congr fun y => congrArg _ (funext fun j => hz z y j)

theorem separate (μ : I → Chance X) (ν : I → Chance Y) (g : I → X → Y → Z)
    (s : Finset I) (x : I → X) (y : I → Y) :
    over (fun i => (μ i).bind fun a => (ν i).map (g i a)) s (fun i => g i (x i) (y i)) =
    (over μ s x).bind (fun a => (over ν s y).map fun b i => g i (a i) (b i)) := by
  induction s using Finset.induction_on with
  | empty => simp only [empty];rfl
  | @insert i s hi ih =>
    simp only [insert _ _ _ hi,put,ih]
    ext f
    simp only [E_bind,E_map]
    apply congr
    intro z
    rw [swap (ν i) (over μ s x)]
    refine congr _ fun a => congr _ fun w => congr _ fun b => congrArg _ ?_
    funext j
    by_cases hj : j = i <;> simp [hj]

theorem twice (μ : I → Chance X) (ν : I → X → Chance Y) (g : I → X → Y → ℝ)
    (s : Finset I) (x : I → X) (y : I → Y) :
    (over μ s x).E (fun u => (over (fun i => ν i (u i)) s y).E fun v =>
      ∏ i ∈ s, g i (u i) (v i)) = ∏ i ∈ s, (μ i).E (fun a => (ν i a).E (g i a)) := by
  have h (u : I → X) := product (fun i => ν i (u i)) y s (fun i => g i (u i))
  simp_rw [h]
  exact product μ x s (fun i a => (ν i a).E (g i a))

end Chance
end Competing
