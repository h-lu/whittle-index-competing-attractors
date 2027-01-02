module
public import Solutions.Chance.Batch

/-! Diagonal covariance of two sums over the same independent labels. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Function
open scoped Classical
namespace Competing
namespace Chance
variable {X Y Z I J : Type}

def offset (ν : Chance X) (f : X → ℝ) (x : X) := f x - ν.E f
def cov (ν : Chance X) (f g : X → ℝ) := ν.E (fun x => f x * g x) - ν.E f * ν.E g

@[simp] theorem offset_zero (ν : Chance X) (f : X → ℝ) : ν.E (offset ν f) = 0 := by
  unfold offset
  simp only [ν.sub,ν.const,sub_self]

theorem offsets (ν : Chance X) (f g : X → ℝ) :
    ν.E (fun x => offset ν f x * offset ν g x) = ν.cov f g := by
  simp only [offset,cov,sub_mul,mul_sub,ν.sub,ν.right,ν.mul,ν.const]
  ring

variable [Fintype I] (ν : I → Chance X)
theorem diagonal (f g : I → X → ℝ) :
    (batch ν).E (fun x => (∑ i, offset (ν i) (f i) (x i)) *
      (∑ i, offset (ν i) (g i) (x i))) = ∑ i, (ν i).cov (f i) (g i) := by
  simp only [sum_mul,mul_sum,Chance.sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_eq_single i]
  · rw [marginal ν i (fun y => offset (ν i) (f i) y * offset (ν i) (g i) y),offsets]
  · intro j _ hj
    have hs : Uses {i} (fun x : I → X => offset (ν i) (f i) (x i)) := by
      intro z w he;dsimp only;rw [he i (mem_singleton_self _)]
    have ht : Uses {j} (fun x : I → X => offset (ν j) (g j) (x j)) := by
      intro z w he;dsimp only;rw [he j (mem_singleton_self _)]
    have he := factor ν (fun i => (ν i).point) (subset_univ _)
      (disjoint_singleton.mpr hj.symm) hs ht
    change _ = (batch ν).E _ * (batch ν).E _ at he
    exact he.trans (by rw [marginal,offset_zero,zero_mul])
  simp

end Chance
end Competing
