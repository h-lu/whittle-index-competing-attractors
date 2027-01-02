module
public import Solutions.Chance.Batch

/-! A finite change of law with a second-moment lower bound. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Function
open scoped Classical
namespace Competing
namespace Chance
variable {X Y Z I J : Type}

structure Density (μ : Chance X) where
  w : X → ℝ
  pos : ∀ x, 0 ≤ w x
  total : μ.E w = 1

namespace Density
variable {μ : Chance X} (d : Density μ)

def law : Chance X where
  E f := μ.E (fun x => d.w x * f x)
  add f g := by simp only [mul_add,μ.add]
  mul a f := by simp only [mul_left_comm _ a,μ.mul]
  mono h := μ.mono fun x => mul_le_mul_of_nonneg_left (h _) (d.pos x)
  one := by simpa using d.total
  finite := by
    obtain ⟨s,hs⟩ := μ.finite
    exact ⟨s,fun _ _ h => hs _ _ fun x hx => by rw [h _ hx]⟩

theorem eval (f) : d.law.E f = μ.E fun x => d.w x * f x := rfl

open Real
theorem pay {p : X → Prop} {c : ℝ} (h : 1/2 ≤ d.law.pr p)
    (hm : μ.E (fun x => d.w x ^ 2) ≤ exp c) :
    1/4 * exp (-c) ≤ μ.pr p := by
  let M := exp c
  have hh : 0 < M := exp_pos _
  have hi (x) : 4*M*(d.w x * ind (p x)) ≤ d.w x ^ 2 + 4*M^2*ind (p x) := by
    by_cases hp : p x
    · rw [yes hp];linarith [sq_nonneg (d.w x - 2*M)]
    rw [no hp];linarith [sq_nonneg (d.w x)]
  have he := μ.mono hi
  rw [mul,add,mul] at he
  rw [pr,eval] at h
  rw [pr,exp_neg,← div_eq_mul_inv,div_le_iff₀ hh]
  apply le_of_mul_le_mul_left _ hh
  change _ ≤ M at hm
  linarith [mul_le_mul_of_nonneg_left h hh.le]

variable [Fintype I] {ν : I → Chance X} (D : ∀ i, Density (ν i))

def many : Density (batch ν) where
  w x := ∏ i, (D i).w (x i)
  pos _ := prod_nonneg fun i _ => (D i).pos _
  total := by rw [E_prod ν (fun i => (D i).w)];simp [total]

theorem tensor : (many D).law = batch (fun i => (D i).law) := by
  apply joint
  intro f
  rw [eval,E_prod]
  dsimp only [many]
  simp only [← prod_mul_distrib,eval]
  exact E_prod ν (fun i x => (D i).w x * f i x)

theorem square :
    (batch ν).E (fun x => (many D).w x ^ 2) = ∏ i, (ν i).E (fun x => (D i).w x ^ 2) := by
  dsimp only [many]
  simp only [← prod_pow]
  exact E_prod ν (fun i x => (D i).w x ^ 2)

end Density

end Chance
end Competing
