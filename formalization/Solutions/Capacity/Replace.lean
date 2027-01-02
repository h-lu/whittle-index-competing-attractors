module
public import Solutions.Capacity.Outside

/-! Stationary estimates via successive replacement by reference steps.
Only the last transition needs a small conditional error on the good set. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Real Finset
open scoped Classical
namespace Competing.FinChain
variable {X : Type*} [Fintype X] {p f g : X → ℝ} {Q R : FinChain X}
  {A G : X → Prop} {e c : ℝ}

def av (p : X → ℝ) : (X → ℝ) →ₗ[ℝ] ℝ where
  toFun f := ∑ i, p i * f i
  map_add' f g := by simp [mul_add,sum_add_distrib]
  map_smul' c f := by simp [mul_sum,mul_left_comm]

theorem av_apply (p f : X → ℝ) : av p f = ∑ i, p i * f i := rfl

def keep (G : X → Prop) (g : X → ℝ) (i : X) := if G i then g i else 0

def sameOn (Q R : FinChain X) (A : X → Prop) :=
  ∀ i, A i → ∀ f, Q.T f i = R.T f i

theorem pow_bound (Q : FinChain X) (h : 0 ≤ f) (h' : f ≤ fun _ => c) (n : ℕ) :
    0 ≤ (Q.T^n) f ∧ (Q.T^n) f ≤ fun _ => c :=
  ⟨(map_zero _).symm.le.trans (Q.pow_mono h _),
    (Q.pow_mono h' _).trans_eq (Q.pow_const ..)⟩

theorem T_bound (Q : FinChain X) (h : 0 ≤ f) (h' : f ≤ fun _ => c) :
    0 ≤ Q.T f ∧ Q.T f ≤ fun _ => c := by simpa using Q.pow_bound h h' 1

omit [Fintype X] in
theorem keep_bounds (G : X → Prop) (hf : 0 ≤ f) (hu : ∀ i, G i → f i ≤ e) (he : 0 ≤ e) :
    0 ≤ keep G f ∧ keep G f ≤ fun _ => e := by
  constructor <;> intro i <;> rw [keep] <;> split
  · exact hf i
  · exact le_rfl
  · exact hu i ‹_›
  exact he

omit [Fintype X] in
theorem keep_diff (G : X → Prop) (hf : 0 ≤ f) (hu : f ≤ fun _ => 1) :
    keep G f ≤ f ∧ f ≤ keep G f + miss G := by
  constructor <;> intro i <;> by_cases h : G i
  · exact (ite_eq_left h).le
  · exact (ite_eq_right h).trans_le (hf i)
  · simp [keep,miss,h]
  simpa [keep,miss,h] using hu i

namespace Balanced
variable (hp : R.Balanced p)
include hp

theorem av_T (f : X → ℝ) : av p (R.T f) = av p f := hp.2.2 _

theorem av_const (c : ℝ) : av p (fun _ => c) = c := by
  rw [av_apply,← sum_mul,hp.2.1,one_mul]

theorem av_mono (h : f ≤ g) : av p f ≤ av p g :=
  sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (hp.1 i)

theorem av_nonneg (h : 0 ≤ f) : 0 ≤ av p f := (map_zero _).symm.le.trans (hp.av_mono h)

theorem replace_step (h : Q.sameOn R A) (hl : 0 ≤ f) (hu : f ≤ fun _ => e) :
    |av p f - av p (Q.T f)| ≤ e * av p (miss A) := by
  have hv (i) : |R.T f i - Q.T f i| ≤ e * miss A i := by
    rw [miss]
    split
    next hi => rw [h i hi,sub_self,abs_zero,mul_zero]
    rw [mul_one]
    have h1 := R.T_bound hl hu
    have h2 := Q.T_bound hl hu
    simp only [Pi.le_def,Pi.zero_apply] at h1 h2
    exact abs_le.mpr (by constructor <;> linarith [h1.1 i,h2.1 i,h1.2 i,h2.2 i])
  rw [← hp.av_T f,← map_sub,av_apply,av_apply,mul_sum]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun i _ => ?_)
  rw [abs_mul,abs_of_nonneg (hp.1 i),Pi.sub_apply,mul_left_comm e]
  exact mul_le_mul_of_nonneg_left (hv i) (hp.1 i)

theorem replace_steps (h : Q.sameOn R A) (hl : 0 ≤ f) (hu : f ≤ fun _ => e) (n : ℕ) :
    |av p f - av p ((Q.T^n) f)| ≤ n * e * av p (miss A) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hv := Q.pow_bound hl hu n
    rw [pow_succ',mul_apply_eq_comp]
    exact (abs_sub_le _ (av p ((Q.T^n) f)) _).trans
      ((add_le_add ih (hp.replace_step h hv.1 hv.2)).trans_eq (by push_cast;ring))

end Balanced
end Competing.FinChain
