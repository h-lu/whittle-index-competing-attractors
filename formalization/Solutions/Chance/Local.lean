module
public import Solutions.Chance.Field

/-! Local observations and refreshing a finite time window. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Function
open scoped Classical
namespace Competing
namespace Chance
variable {X Y Z I J : Type}

def Uses (s : Finset I) (f : (I → X) → Y) :=
  ∀ ⦃x y⦄, (∀ i ∈ s, x i = y i) → f x = f y

theorem Uses.comp {s : Finset I} {f : (I → X) → Y} (hf : Uses s f) (g : Y → Z) :
    Uses s (fun y => g (f y)) := fun _ _ h => congrArg _ (hf h)

theorem Uses.mono {s t : Finset I} {f : (I → X) → Y} (hf : Uses s f) (h : s ⊆ t) :
    Uses t f := fun _ _ hh => hf fun _ hi => hh _ (h hi)

variable [DecidableEq I] (μ : I → Chance X) {s t : Finset I} (x y : I → X)

theorem couple {f g : (I → X) → ℝ}
    (h : ∀ u v, (∀ i ∈ s, u i = v i) → (∀ i ∉ s, u i = x i ∧ v i = y i) → f u = g v) :
    (over μ s x).E f = (over μ s y).E g := by
  induction s using Finset.induction_on generalizing f g with
  | empty =>
    rw [empty,empty]
    exact h x y (by simp) (by simp)
  | @insert i s hi ih =>
    rw [sample _ _ hi,sample _ _ hi]
    apply (μ i).congr
    intro z
    apply ih
    intro u v he ho
    refine h _ _ (fun j hj => ?_) (fun j hj => ?_)
    · rcases mem_insert.mp hj with rfl|hj
      · simp
      have hn : j ≠ i := ne_of_mem_of_not_mem hj hi
      rw [update_of_ne hn,update_of_ne hn,he j hj]
    · have hn : j ≠ i := fun ha => hj (mem_insert.mpr (Or.inl ha))
      rw [update_of_ne hn,update_of_ne hn]
      exact ho j (fun hv => hj (mem_insert_of_mem hv))

theorem source {f : (I → X) → ℝ} (hf : Uses s f) :
    (over μ s x).E f = (over μ s y).E f := couple μ x y fun _ _ he _ => hf he

theorem localize {f : (I → X) → ℝ} (h : s ⊆ t) (hf : Uses s f) :
    (over μ t x).E f = (over μ s y).E f := by
  rw [replace _ _ h,E_bind,← (over μ (t \ s) x).const ((over μ s y).E f)]
  exact congr _ fun z => source μ z y hf

theorem hold {f : (I → X) → ℝ} (hf : Uses t f) (hd : Disjoint s t) (g : (I → X) → ℝ) :
    (over μ s x).E (fun y => f y * g y) = f x * (over μ s x).E g := by
  rw [← mul]
  exact couple _ _ _ fun u v he ho => congrArg₂ (· * ·)
    (hf fun i hi => (ho _ (disjoint_right.mp hd hi)).1)
    (congrArg g (funext fun i => if hi : i ∈ s then he _ hi
      else (ho _ hi).1.trans (ho _ hi).2.symm))

theorem factor {u : Finset I} (h : t ⊆ u) (hd : Disjoint s t)
    {f g : (I → X) → ℝ} (hf : Uses s f) (hg : Uses t g) :
    (over μ u x).E (fun y => f y * g y) = (over μ u x).E f * (over μ u x).E g := by
  rw [localize μ x x h hg,replace _ _ h,E_bind,E_bind,← right]
  refine congr _ fun z => ?_
  rw [hold μ z hf hd.symm,source μ z x hg,outside μ t z f]
  exact fun _ hz => hf fun _ hi => hz _ (disjoint_left.mp hd hi)

theorem product (s : Finset I) (f : I → X → ℝ) :
    (over μ s x).E (fun y => ∏ i ∈ s, f i (y i)) = ∏ i ∈ s, (μ i).E (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [sample _ _ hi,prod_insert hi,update_self]
    have ht (y : I → X) (z : X) : (∏ j ∈ s, f j (update y i z j)) = ∏ j ∈ s, f j (y j) :=
      prod_congr rfl fun j hj => congrArg _ (update_of_ne (ne_of_mem_of_not_mem hj hi) ..)
    simp only [ht,Chance.mul,ih,right]

end Chance
end Competing
