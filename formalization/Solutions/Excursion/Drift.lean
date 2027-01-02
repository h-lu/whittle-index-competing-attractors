module
public import Solutions.Excursion.Landing

/-! Drift comparison in a region from which the stopping set is avoided.
No stopping-time convention about a return at time zero is needed. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter Topology Finset Real
open scoped Classical
namespace Competing.FinChain
variable {X : Type*} [Fintype X] {Q : FinChain X} {B : X → Prop} {x : X}
  {M e c : ℝ} {n : ℕ} {f : X → ℝ}

theorem telescope (Q : FinChain X) (f : X → ℝ) (x : X) (n : ℕ) :
    ∑ j ∈ range n, (Q.T^j) (f-Q.T f) x = f x - (Q.T^n) f x := by
  have he (j) : (Q.T^j) (f-Q.T f) x = (Q.T^j) f x - (Q.T^(j+1)) f x := by
    rw [map_sub,pow_succ,mul_apply_eq_comp]
    rfl
  simp_rw [he]
  rw [sum_range_sub' (fun j => (Q.T^j) f x),pow_zero]
  rfl

theorem drift_upper (h : ∀ y, f y - Q.T f y ≤ c) (x : X) (n : ℕ) :
    f x - (Q.T^n) f x ≤ n*c := by
  rw [← telescope]
  refine (sum_le_sum (g := fun _ => c) fun j _ =>
    (Q.pow_mono (f := f - Q.T f) (g := fun _ => c) h j x).trans_eq
      (congrFun (Q.pow_const j c) x)).trans_eq (by simp)

theorem drift_lower (h : ∀ y, c ≤ f y - Q.T f y) (x : X) (n : ℕ) :
    n*c ≤ f x - (Q.T^n) f x := by
  rw [← telescope]
  refine le_trans (b := ∑ _j ∈ range n, c) (by simp) (sum_le_sum fun j _ =>
    (congrFun (Q.pow_const j c) x).symm.trans_le
      (Q.pow_mono (f := fun _ => c) (g := f - Q.T f) h j x))

namespace absorbing
variable (h : Q.absorbing B)
include h

theorem positive {x} (hx : ¬ B x) : 1 ≤ Q.duration B x := by
  rw [h.eq x,ite_eq_right hx]
  exact le_add_of_nonneg_right (Q.const_le_T h.nonneg _)

theorem step (x) : Q.duration B x - Q.T (Q.duration B) x ≤ 1 := by
  rw [h.eq x]
  split
  · linarith [Q.const_le_T h.nonneg x]
  linarith

theorem estimate (hm : 0 ≤ M) (hu : ∀ i, Q.duration B i ≤ M)
    (ha : ∀ j < n, Q.inside j x (fun y => ¬ B y) e) :
    n * (1 - (1+M)*e) ≤ Q.duration B x - (Q.T^n) (Q.duration B) x := by
  rw [← telescope]
  refine le_trans (b := ∑ _i ∈ range n, (1 - (1+M)*e)) (by simp; linarith)
    (sum_le_sum fun j hj => (ha j (mem_range.mp hj)).lower (by positivity) ?_ ?_)
  · intro i hi
    change 1 ≤ Q.duration B i - Q.T (Q.duration B) i
    rw [h.eq i,ite_eq_right hi]
    exact le_of_eq (by ring)
  intro i
  change 1 - (1+M) ≤ Q.duration B i - Q.T (Q.duration B) i
  linarith [Q.T_le_const hu i,h.nonneg i]

theorem region_lower {A : X → Prop} (hm : 1 ≤ M) (hu : ∀ i, Q.duration B i ≤ M)
    (hn : 0 < n) (he : 0 ≤ e) (hx : A x)
    (ha : ∀ i, A i → (∀ j < n, Q.inside j i (fun y => ¬ B y) e) ∧ Q.inside n i A e) :
    1 ≤ 3*M*e := by
  let S := univ.filter A
  obtain ⟨i,hi,hl⟩ := exists_min_image S (Q.duration B) ⟨x,mem_filter.mpr ⟨mem_univ _,hx⟩⟩
  obtain ⟨h1,h2⟩ := ha i (mem_filter.mp hi).2
  have hh := h.estimate (zero_le_one.trans hm) hu h1
  have ht := h2.lower (zero_le_one.trans hm) (fun j hj => hl j (mem_filter.mpr ⟨mem_univ _,hj⟩))
    (fun j => (sub_nonpos.mpr (hu i)).trans (h.nonneg j))
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have h0 := (zero_le_one.trans hm)
  have hu' : (n:ℝ) * (1 - (1+M)*e) ≤ M*e := by linarith
  have hh' : 1 - (1+M)*e ≤ M*e :=
    le_of_mul_le_mul_left (hu'.trans (le_mul_of_one_le_left (mul_nonneg h0 he) hn'))
      (zero_lt_one.trans_le hn')
  linarith [mul_le_mul_of_nonneg_right hm he]

end absorbing
end Competing.FinChain
