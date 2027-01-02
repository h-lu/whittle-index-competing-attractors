module
public import Solutions.Neutral.Word

/-! Signed changes are always other action minus reference action.
The response at age k is the surviving signed birth, with no reset
term. Its reading is exactly the signed physical slope at lag k+1. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset
open scoped Classical
namespace Competing.Memory
open Node Mass Support
variable {m p : ℕ}

def array (u : Mass (Node m p)) : V (size m p) := vec fun j => (coeff u (num.symm j) : ℝ)

def scan (m p : ℕ) : V (size m p) →ₗ[ℝ] ℝ where
  toFun x := through x (D₀ m p)
  map_add' := by intros; simp [through,sum_add_distrib]
  map_smul' := by intros; simp [through,mul_sum]

theorem scan_eq (x : V (size m p)) : scan m p x = through x (D₀ m p) := rfl

theorem scan_array (u : Mass (Node m p)) : scan m p (array u) = (u readTest:ℝ) := by
  rw [scan_eq,through]
  simp only [array,vec_apply,← Rat.cast_sum,partial_sum]
  refine congrArg (fun f => (u f:ℝ)) ?_
  ext x
  simp [mem_Iic,← above_iff,readTest]

namespace Hardware
variable (A : Hardware m p)

def impulse (i : Ctrl m) (k : Age p) : V (size m p) :=
  if ref i then -array (A.effect i k) else array (A.effect i k)
def line (i : Ctrl m) (k : Age p) : ℚ := if ref i then -A.slope i k else A.slope i k
def impact (k : Age p) (a : Ctrl m → ℝ) : V (size m p) := ∑ i, a i • A.impulse i k
def reading (k : Age p) (a : Ctrl m → ℝ) := ∑ i, a i * A.line i k

theorem scan_impulse (i k) : scan m p (A.impulse i k) = (A.line i k:ℝ) := by
  unfold impulse line
  split <;> simp [scan_array,slope_read]

theorem scan_impact (k a) : scan m p (A.impact k a) = A.reading k a := by
  simp [impact,reading,map_sum,A.scan_impulse]

theorem diff (v) (i : Ctrl m) (j : State (size m p)) :
    (A.arm v).real.P true (num (ctrl i)) j - (A.arm v).real.P false (num (ctrl i)) j =
      array (A.effect i 0) j := by
  obtain ⟨y,rfl⟩ := num.surjective j
  change ((A.arm v).transition true _ _ : ℝ) - ((A.arm v).transition false _ _ : ℝ) = _
  rw [transition,transition,← Rat.cast_sub,coeff,coeff,A.step_diff,array,vec_apply,
    Equiv.symm_apply_apply]
  rfl

namespace Legal
variable {A} (h : A.Legal)
include h

theorem forward_array (u : Mass (Node m p)) (j) :
    h.Q.forward (array u) j = (u (A.evolve normal (flag (num.symm j))) : ℝ) := by
  rw [FinChain.forward_apply]
  simp only [array,vec_apply,Q_entry,← Rat.cast_mul,← Rat.cast_sum]
  rw [← num.sum_comp]
  simpa only [row,coeff,evolve,Equiv.symm_apply_apply] using
    congrArg (Rat.cast : ℚ → ℝ) (basis u (A.evolve normal (flag (num.symm j))))

theorem advance_impulse (i : Ctrl m) (k : Fin p) :
    h.Q.forward (A.impulse i k.castSucc) = A.impulse i k.succ := by
  have he : h.Q.forward (array (A.effect i k.castSucc)) = array (A.effect i k.succ) := by
    ext j
    rw [h.forward_array,h.push_effect]; rfl
  simp only [impulse]
  split <;> simp [he]

theorem expire_impulse (i : Ctrl m) : h.Q.forward (A.impulse i (Fin.last p)) = 0 := by
  have he : h.Q.forward (array (A.effect i (Fin.last p))) = 0 := by
    ext j
    rw [h.forward_array,h.end_effect,Rat.cast_zero,PiLp.zero_apply]
  simp only [impulse]
  split <;> simp [he]

theorem carry (a : Ctrl m → ℝ) (k : Age p) :
    (h.Q.forward ^ k.val) (A.impact 0 a) = A.impact k a := by
  induction k using Fin.induction with
  | zero => simp
  | succ k ih =>
    rw [Fin.val_succ,pow_succ',mul_apply_eq_comp,← Fin.val_castSucc k,ih]
    simp [impact,map_sum,h.advance_impulse]

theorem expire (a : Ctrl m → ℝ) : (h.Q.forward ^ (p+1)) (A.impact 0 a) = 0 := by
  have hh := h.carry a (Fin.last p)
  rw [Fin.val_last] at hh
  rw [pow_succ',mul_apply_eq_comp,hh]
  simp [impact,map_sum,h.expire_impulse]

theorem neutral_impulse (k : Age p) : A.impulse (d0 m) k = 0 := by
  have he : A.effect (d0 m) k = 0 := by simp [effect,h.same h.neutral]
  have ha : array (0 : Mass (Node m p)) = 0 := by ext; simp [array,coeff]
  simp [impulse,he,ha]

end Legal
end Hardware
end Competing.Memory
