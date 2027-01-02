module
public import Solutions.Logic.Inventory
public import Solutions.Escape.Stable

/-! A transfer between the two reservoir states is an actual
simplex displacement. Its direct effect on the next reference step
is zero but the current reading changes by the prescribed amount. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Filter Topology Function
namespace Competing.Memory
open Node
variable {m p : ℕ} {A : Hardware m p} {v : QVec (size m p)} {q e : ℝ}
  {x : V (size m p)}

def atomAt (m p : ℕ) (b : Bool) : V (size m p) :=
  vec fun i => if i = num (pool b) then 1 else 0

theorem atom_sum (m p b) : ∑ i, atomAt m p b i = 1 := by simp [atomAt]

theorem scan_atom (m p b) : scan m p (atomAt m p b) = if b then 1 else 0 := by
  simp [scan_eq,through,atomAt,← above_iff,above]

theorem atom_ctrl (m p b i) : atomAt m p b (place m p i) = 0 := by
  simp [atomAt,place]

namespace Hardware
def bump (A : Hardware m p) (x : V (size m p)) (e : ℝ) :=
  x + ((A.ε:ℝ)*e) • (atomAt m p true - atomAt m p false)

theorem bump_zero (A : Hardware m p) (x) : A.bump x 0 = x := by simp [bump]
theorem bump_cont (A : Hardware m p) (x) : Continuous (A.bump x) := by unfold bump;fun_prop

theorem bump_simple (hx : simplex x) (he : 0 ≤ (A.ε:ℝ)*e)
    (ha : (A.ε:ℝ)*e ≤ x (num (pool false))) : simplex (A.bump x e) := by
  constructor
  · intro i
    simp only [bump,PiLp.add_apply,PiLp.smul_apply,PiLp.sub_apply,smul_eq_mul,atomAt,vec_apply]
    split_ifs with h h' h'
    · simpa using hx.1 i
    · linarith [hx.1 i]
    · rw [h'];linarith
    simpa using hx.1 i
  change ∑ i, A.bump x e i = 1
  simp only [bump,PiLp.add_apply,PiLp.smul_apply,PiLp.sub_apply,smul_eq_mul,
    sum_add_distrib,← mul_sum,sum_sub_distrib,atom_sum,sub_self,mul_zero,add_zero]
  exact hx.2

theorem Preset.bump (hx : A.Preset x) (e) : A.Preset (A.bump x e) := by
  intro i
  simp [Hardware.bump,atom_ctrl,hx i]

namespace Legal
variable (h : A.Legal)
include h

theorem forward_atom (b j) :
    h.Q.forward (atomAt m p b) j = (A.row (num (pool b)) j:ℝ) := by
  rw [FinChain.forward_apply]
  simp [atomAt,h.Q_entry]

theorem forward_bump (x e) : h.Q.forward (A.bump x e) = h.Q.forward x := by
  have he : h.Q.forward (atomAt m p true) = h.Q.forward (atomAt m p false) := by
    ext j
    rw [h.forward_atom,h.forward_atom,row,row,Equiv.symm_apply_apply,Equiv.symm_apply_apply]
    rfl
  rw [bump,map_add,map_smul,map_sub,he,sub_self,smul_zero,add_zero]

theorem bump_read (q x e) : A.y q (A.bump x e) = A.y q x + e := by
  rw [y,y,bump,map_add,map_smul,map_sub,scan_atom,scan_atom]
  simp only [ite_true,Bool.false_eq_true,ite_false,sub_zero,smul_eq_mul,mul_one]
  field_simp [h.eps_real.ne']
  ring

theorem pos (v : QVec (size m p)) : (A.arm v).real.positive := by
  intro i a j
  obtain ⟨r,rfl⟩ := num.surjective i
  obtain ⟨s,rfl⟩ := num.surjective j
  change 0 < ((A.arm v).transition a (num r) (num s):ℝ)
  rw [A.transition]
  exact Rat.cast_pos.mpr (h.step_pos ..)

end Legal
end Hardware
end Competing.Memory
