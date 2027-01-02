module
public import Solutions.Chance.Law

/-! Sampling finite paths and changing observations. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Function
open scoped Classical
namespace Competing
namespace Chance
variable {X Y Z I J : Type}

def pure (x : X) : Chance X where
  E f := f x
  add _ _ := rfl
  mul _ _ := rfl
  mono h := h x
  one := rfl
  finite := ⟨{x},fun _ _ h => h x (mem_singleton_self _)⟩

variable (μ : Chance X)

def bind (ν : X → Chance Y) : Chance Y where
  E f := μ.E fun x => (ν x).E f
  add f g := by simp only [Chance.add]
  mul a f := by simp only [Chance.mul]
  mono h := μ.mono fun x => (ν x).mono h
  one := by simp only [Chance.one]
  finite := by
    obtain ⟨s,hs⟩ := μ.finite
    choose t ht using fun x => (ν x).finite
    exact ⟨s.biUnion t,fun f g h => hs _ _ fun x hx =>
      ht x f g fun y hy => h _ (mem_biUnion.mpr ⟨x,hx,hy⟩)⟩

def map (g : X → Y) := μ.bind fun x => pure (g x)

@[simp] theorem E_pure (x : X) (f) : (pure x).E f = f x := rfl
@[simp] theorem E_bind (ν : X → Chance Y) (f) :
    (μ.bind ν).E f = μ.E fun x => (ν x).E f := rfl
@[simp] theorem E_map (g : X → Y) (f) :
    (μ.map g).E f = μ.E fun x => f (g x) := rfl

theorem map_map (g : X → Y) (f : Y → Z) : (μ.map g).map f = μ.map (fun x => f (g x)) := rfl
theorem map_bind (g : X → Chance Y) (f : Y → Z) :
    (μ.bind g).map f = μ.bind (fun x => (g x).map f) := rfl
theorem assoc (g : X → Chance Y) (f : Y → Chance Z) :
    (μ.bind g).bind f = μ.bind (fun x => (g x).bind f) := rfl
theorem map_id : μ.map id = μ := rfl
theorem commute (ν : Chance Y) (g : X → Y → Chance Z) :
    μ.bind (fun x => ν.bind (g x)) = ν.bind (fun y => μ.bind (fun x => g x y)) :=
  ext fun f => μ.swap ν (fun x y => (g x y).E f)

theorem cond {p : Prop} (f g : X → ℝ) :
    μ.E (fun x => if p then f x else g x) = if p then μ.E f else μ.E g := by
  by_cases hp : p <;> simp [hp]

def weights [Fintype X] (w : X → ℝ) (hw : ∀ x, 0 ≤ w x) (hs : ∑ x, w x = 1) : Chance X where
  E f := ∑ x, w x * f x
  add _ _ := by simp [mul_add,sum_add_distrib]
  mul _ _ := by simp [mul_sum,mul_left_comm]
  mono h := sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (hw _)
  one := by simpa using hs
  finite := ⟨univ,fun _ _ h => sum_congr rfl fun x hx => congrArg _ (h x hx)⟩

@[simp] theorem E_weights [Fintype X] (w : X → ℝ) (hw hs f) :
    (weights w hw hs).E f = ∑ x, w x * f x := rfl

@[simp] theorem pm_weights [Fintype X] (w : X → ℝ) (hw hs x) :
    (weights w hw hs).pm x = w x := by simp [pm]

theorem pm_ext [Fintype X] {μ ν : Chance X} (h : ∀ x, μ.pm x = ν.pm x) : μ = ν := by
  ext f;rw [μ.expand,ν.expand];simp_rw [h]

open Memory
def rational [Fintype X] {u : Mass X} (h : Mass.prob u) : Chance X :=
  weights (fun x => Mass.coeff u x) (fun x => Rat.cast_nonneg.mpr (Mass.plus_coeff h.1 x))
    (by rw [← Rat.cast_sum,Mass.total,h.2,Rat.cast_one])

@[simp] theorem pm_rational [Fintype X] {u : Mass X} (h : Mass.prob u) (x) :
    (rational h).pm x = Mass.coeff u x := by simp only [rational,pm_weights]

theorem cast_E [Fintype X] {u : Mass X} (h : Mass.prob u) (f : X → ℚ) :
    (rational h).E (fun x => f x) = (u f : ℝ) := by
  rw [expand];simp only [pm_rational,← Rat.cast_mul,← Rat.cast_sum,Mass.basis]

end Chance
end Competing
