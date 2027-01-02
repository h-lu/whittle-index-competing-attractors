module
public import Solutions.Chance.Local

/-! Event calculus for finite observations. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Function
open scoped Classical
namespace Competing
namespace Chance
variable {X Y Z I J : Type}

def ind (p : Prop) : ℝ := if p then 1 else 0

@[simp] theorem yes {p : Prop} (h : p) : ind p = 1 := ite_eq_left h
@[simp] theorem no {p : Prop} (h : ¬p) : ind p = 0 := ite_eq_right h

theorem ind₀ (p : Prop) : 0 ≤ ind p := by unfold ind;split <;> norm_num
theorem ind₁ (p : Prop) : ind p ≤ 1 := by unfold ind;split <;> norm_num
theorem meet (p q : Prop) : ind (p ∧ q) = ind p * ind q := by by_cases h : p <;> simp [h]
theorem reverse (p : Prop) : ind (¬p) = 1-ind p := by by_cases h : p <;> simp [h]

variable (μ : Chance X) (p q : X → Prop)
def pr := μ.E (fun x => ind (p x))
theorem pos : 0 ≤ μ.pr p := μ.lower fun _ => ind₀ _
theorem le : μ.pr p ≤ 1 := μ.upper fun _ => ind₁ _
theorem compl : μ.pr (fun x => ¬p x) = 1 - μ.pr p := by simp only [pr,reverse,sub,const]
@[simp] theorem certain (h : ∀ x, p x) : μ.pr p = 1 := by simp [pr,h]
@[simp] theorem never (h : ∀ x, ¬p x) : μ.pr p = 0 := by simp [pr,h]

@[simp] theorem pr_map (g : X → Y) (p : Y → Prop) :
    (μ.map g).pr p = μ.pr (fun x => p (g x)) := rfl
@[simp] theorem pr_bind (g : X → Chance Y) (p : Y → Prop) :
    (μ.bind g).pr p = μ.E (fun x => (g x).pr p) := rfl

variable {p q}
theorem incl (h : ∀ x, p x → q x) : μ.pr p ≤ μ.pr q :=
  μ.mono fun x => by
    by_cases hh : p x
    · exact (ind₁ _).trans_eq (yes (h x hh)).symm
    rw [no hh];exact ind₀ _

theorem iff (h : ∀ x, p x ↔ q x) : μ.pr p = μ.pr q := congrArg _ (funext fun x => propext (h x))

theorem add_union (p q) : μ.pr (fun x => p x ∨ q x) + μ.pr (fun x => p x ∧ q x)
    = μ.pr p + μ.pr q := by
  simp only [pr,← add]
  exact μ.congr fun x => by by_cases h : p x <;> simp [h,add_comm]

theorem either (p q) : μ.pr (fun x => p x ∨ q x) ≤ μ.pr p + μ.pr q :=
  (le_add_of_nonneg_right (μ.pos _)).trans_eq (μ.add_union p q)

theorem cover {r : X → Prop} (h : ∀ x, p x → q x ∨ r x) : μ.pr p ≤ μ.pr q + μ.pr r :=
  (μ.incl h).trans (μ.either q r)

theorem many (s : Finset I) (f : I → X → Prop) :
    μ.pr (fun x => ∃ i ∈ s, f i x) ≤ ∑ i ∈ s, μ.pr (f i) := by
  rw [pr,← show μ.E (fun x => ∑ i ∈ s, ind (f i x)) = ∑ i ∈ s, μ.pr (f i) from μ.sum ..]
  apply μ.mono
  intro x
  by_cases h : ∃ i ∈ s, f i x
  · rw [yes h];obtain ⟨i,hi,hf⟩ := h
    exact (yes hf).symm.trans_le (single_le_sum (f := fun j => ind (f j x)) (fun _ _ => ind₀ _) hi)
  rw [no h];exact sum_nonneg fun _ _ => ind₀ _

theorem all_le (s : Finset I) (f : I → X → Prop)
    (h : ∀ x, p x → ∃ i ∈ s, f i x) {a : ℝ} (hl : ∀ i ∈ s, μ.pr (f i) ≤ a) :
    μ.pr p ≤ s.card * a :=
  (μ.incl h).trans ((μ.many s f).trans ((sum_le_sum hl).trans_eq (by rw [sum_const,nsmul_eq_mul])))

theorem independent [DecidableEq I] (ν : I → Chance X) (x : I → X)
    {s t u : Finset I} (h : t ⊆ u) (hd : Disjoint s t)
    {p q : (I → X) → Prop} (hp : Uses s p) (hq : Uses t q) :
    (over ν u x).pr (fun y => p y ∧ q y) = (over ν u x).pr p * (over ν u x).pr q := by
  simp only [pr,meet]
  exact factor ν x h hd (hp.comp ind) (hq.comp ind)

end Chance
end Competing
