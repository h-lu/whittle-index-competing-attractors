module
public import Solutions.Assembly.Events

/-! The exact contents on each circuit residue. Only the two
selected copies need any constraint on their represented data. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Function
open scoped Classical
namespace Competing.Calendar.Assembly
open Machine
variable {I : Type} {v u p a b : ℝ}
namespace Spec
open Wire Line
variable [Fintype I] {S : Spec I} {z : S.Trace} {d t : ℕ → ℝ} {k l : ℕ}
variable {x : Analog}

def seed (S : Spec I) (x : Analog) (i : I) : ℝ :=
  match S.source i with
  | .blank => 0
  | .cold => 1
  | .tape => x.val

omit [Fintype I] in
theorem seed_unit (S : Spec I) (x) (i) : U (S.seed x i) := by
  rw [seed];cases S.source i
  · exact uz
  · exact x.property
  exact uo

def contents (S : Spec I) (x : Analog) (j : ℕ) := S.compute^[j] (S.seed x)

omit [Fintype I] in
theorem contents_unit (S : Spec I) (x j) : ∀ i, U (S.contents x j i) := by
  induction j with
  | zero => exact S.seed_unit x
  | succ j ih =>
    intro i
    unfold contents
    rw [iterate_succ_apply']
    exact (S.logic i).unit _ ih

def discount (j : ℕ) := (1/2:ℝ)^j
theorem discount_unit (j) : U (discount j) :=
  ⟨by unfold discount;positivity,pow_le_one₀ (by norm_num) (by norm_num)⟩

theorem discount_succ (j) : discount (j+1) = discount j/2 := by
  rw [discount,discount,pow_succ];ring

namespace Powered
variable (H : S.Powered z d t x)
include H

theorem boot (hk : k = 4 ∨ k = 5) :
    S.sourceAt z (k+1) = packed 1 (z k (sync .pick)) (S.seed x) := by
  obtain ⟨hw,ht⟩ := H.exact_ports hk
  funext i
  simp only [sourceAt,comp_apply,H.run.early H.cold le_rfl (show k ≤ S.depth by
    have := S.depth_size;omega),gate_one]
  cases i with
  | scale => rw [sourceRow,at_pin,hw,uo.read];rfl
  | weight => rw [sourceRow,at_pin,(H.vector ..).read];rfl
  | data i =>
    rw [sourceRow,packed,seed,one_mul]
    cases S.source i
    · rw [at_zero,uz.read]
    · rw [at_sub,at_pin,at_pin,ht,read_of_mem x.property]
    rw [at_pin,hw,uo.read]

theorem outside (hk : k < S.cycles) (h₀ : k ≠ 5) (h₁ : k ≠ 6) :
    z k (bank .weight) = 0 := by
  cases k with
  | zero => exact H.cold _
  | succ k =>
    rw [H.run.early H.cold le_rfl (by unfold cycles at hk;omega),gate_one,
      sourceRow,at_pin,H.no_pick (by omega) (by omega),uz.read]

theorem back (k i) :
    z (k+S.cycles) (bank i) = S.send 1 (S.sourceAt z k) i / 2 := by
  have hu : ∀ j, U (S.sourceAt z k j) := fun _ => H.vector .. 
  rw [H.run.feedback,H.idle (by have := S.depth_size;omega),
    Form.cascade_exact hu _ (S.deep i),add_zero,gate_one,(Form.unit 1 hu _).half.read]
  rfl

theorem outside_all (hk : k < S.cycles) (h₀ : k ≠ 5) (h₁ : k ≠ 6) (j : ℕ) :
    z (k+j*S.cycles) (bank .weight) = 0 := by
  induction j with
  | zero => simpa using H.outside hk h₀ h₁
  | succ j ih =>
    rw [Nat.succ_mul,← add_assoc,H.back,send,root,Form.eval,sourceAt,comp_apply,ih,zero_div]

theorem correct (hk : k = 4 ∨ k = 5) (j : ℕ) :
    S.sourceAt z (k+1+j*S.cycles) =
      packed (discount j) (discount j*z k (sync .pick)) (S.contents x j) := by
  induction j with
  | zero => simpa [contents,discount] using H.boot hk
  | succ j ih =>
    rw [Nat.succ_mul,← add_assoc,discount_succ]
    funext i
    rw [sourceAt,comp_apply,H.back,ih,S.exact_send (discount_unit _)
      ((discount_unit j).mul (H.vector ..)) (S.contents_unit x j)]
    unfold contents
    rw [iterate_succ_apply']
    cases i <;> simp [packed] <;> ring

end Powered
end Spec
end Competing.Calendar.Assembly
