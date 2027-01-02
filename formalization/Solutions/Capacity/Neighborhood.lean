module
public import Solutions.Capacity.Hard

/-! Local identities for any point whose priority cutoff falls between
the neutral state and its immediate successor. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter Topology Real Finset
open scoped Classical
namespace Competing
open Support Candidate
variable {d : ℕ} {C : Construction d} {b : Budget} {q : ℝ} {x y : V d} {i : State d}

theorem simplex.part (hx : simplex x) (hy : simplex y) (s : Finset (State d)) :
    (∑ j ∈ s, x j) - ∑ j ∈ s, y j ≤ tv x y := by
  have h (s : Finset (State d)) := abs_sum_le_sum_abs (fun j => x j - y j) s
  have ht : ∑ j, (x j - y j) = 0 := by rw [sum_sub_distrib,← mass,← mass,hx.2,hy.2,sub_self]
  rw [← sum_sub_distrib,tv,← sum_add_sum_compl s (fun j => |x j-y j|)]
  rw [← sum_add_sum_compl s] at ht
  linarith [(le_abs_self _).trans (h s),(neg_le_abs _).trans (h sᶜ)]

theorem simplex.through_tv (hx : simplex x) (hy : simplex y) (i : State d) :
    through x i - through y i ≤ tv x y := hx.part hy (Iic i)

namespace Capacity

def Fits (C : Construction d) (q : ℝ) (x : V d) : Prop :=
  simplex x ∧ before x C.D₀ ≤ q ∧ q ≤ through x C.C₁

def need (C : Construction d) (q : ℝ) (x : V d) := max (q-through x C.D₀) 0

theorem Fits.single (h : Fits C q x) (hp : prices C) :
    Arm.allocation q x C.C₁ = need C q x := by
  have hv := h.2.2
  rw [through_eq,before_adj x hp.1.1] at hv
  rw [Arm.allocation,← before,before_adj x hp.1.1]
  exact min_eq_right (max_le (sub_le_iff_le_add'.mpr hv) (h.1.1 _))

theorem Fits.locate (h : Fits C q x) (hp : prices C) (hr : regions C)
    (hv : ∀ i, 0 < C.π i) (hq : q ∈ C.J.closed)
    {u : Bool} (hz : 0 < z q x i u) (hn : C.D.slack 0 i u ≠ 0) :
    i = C.C₁ ∧ u = true := by
  have hπ := hr.2.2.1
  have h₀ : C.π ∈ C.A₀ := ⟨hπ,by rw [tv_self];exact hr.radius.le⟩
  obtain ⟨_,hs,_,hf⟩ := (hr.2.2.2.1 _ hq).2.2.2.2.2.1 _ h₀
  have hh := (Arm.partial_iff (α := q) (i := C.D₀) hπ).mp
    ⟨hs.2,sub_pos.mp hs.1⟩
  rcases lt_trichotomy i C.D₀ with hi|rfl'|hi
  · exfalso
    cases u
    · rw [priority_false,Arm.full_of_le ((h.1.through_le hi).trans h.2.1),sub_self] at hz
      exact lt_irrefl _ hz
    apply hn
    apply hf
    rw [priority_true,Arm.full_of_le ((hπ.through_le hi).trans hh.1.le)]
    exact hv i
  · subst i
    exact (hn (hf _ _ (by cases u;exact hs.1;exact hs.2))).elim
  cases u
  · exfalso
    apply hn
    apply hf
    rw [priority_false,Arm.empty_of_le hπ (hh.2.le.trans (hπ.through_le hi)),sub_zero]
    exact hv i
  refine ⟨le_antisymm (le_of_not_gt ?_) ?_,rfl⟩
  · intro hi'
    rw [priority_true,Arm.empty_of_le h.1 (h.2.2.trans (h.1.through_le hi'))] at hz
    exact lt_irrefl _ hz
  rw [Fin.le_def,hp.1.1]
  exact hi

theorem Fits.sum (h : Fits C q x) (hp : prices C) (hr : regions C)
    (hv : ∀ i, 0 < C.π i) (hq : q ∈ C.J.closed)
    (f : State d → Bool → ℝ) (hf : ∀ j u, C.D.slack 0 j u = 0 → f j u = 0) :
    ∑ j, ∑ u, z q x j u * f j u = need C q x * f C.C₁ true := by
  have hu (j u) (hne : ¬ (j = C.C₁ ∧ u = true)) : z q x j u * f j u = 0 := by
    rcases (priority_pos h.1 q j u).eq_or_lt with hz|hz
    · rw [← hz,zero_mul]
    exact mul_eq_zero_of_right _ (hf _ _ (by_contra fun he => hne (h.locate hp hr hv hq hz he)))
  rw [sum_eq_single C.C₁]
  · rw [Fintype.sum_bool,hu _ false (by simp),add_zero,priority_true,h.single hp]
  · exact fun i _ hi => sum_eq_zero fun u _ => hu i u (fun he => hi he.1)
  simp

theorem Fits.residual (h : Fits C q x) (hp : prices C) (hr : regions C)
    (hv : ∀ i, 0 < C.π i) (hq : q ∈ C.J.closed) :
    C.D.residualAt q 0 x = C.cheapest * need C q x :=
  (h.sum hp hr hv hq (C.D.slack 0) (fun _ _ he => he)).trans (mul_comm ..)

theorem Fits.diff (h : Fits C q x) (hp : prices C) (hr : regions C)
    (hv : ∀ i, 0 < C.π i) (hq : q ∈ C.J.closed)
    {Q : FinChain (State d)} (hb : C.basic Q) (j : State d) :
    C.D.fluid q x j - Q.clone.fluid q x j =
      need C q x * (C.D.P true C.C₁ j - Q.P C.C₁ j) := by
  simp only [Arm.fluid_apply,← sum_sub_distrib,← mul_sub]
  exact h.sum hp hr hv hq (fun i u => C.D.P u i j - Q.P i j)
    (fun i u he => sub_eq_zero.mpr (hb i u he j))

theorem Fits.distance (h : Fits C q x) (hp : prices C) (hr : regions C)
    (hv : ∀ i, 0 < C.π i) (hq : q ∈ C.J.closed)
    {Q : FinChain (State d)} (hb : C.basic Q) (hD : C.D.Stochastic) :
    tv (C.D.fluid q x) (Q.clone.fluid q x) ≤ need C q x := by
  have hn : 0 ≤ need C q x := le_max_right ..
  simp only [tv,h.diff hp hr hv hq hb,abs_mul,abs_of_nonneg hn,← mul_sum]
  apply (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr
  apply mul_le_mul_of_nonneg_left _ hn
  refine (sum_le_sum fun j _ => (abs_sub ..).trans_eq
    (by rw [abs_of_nonneg (hD.nonneg ..),abs_of_nonneg (Q.nonneg ..)])).trans_eq ?_
  rw [sum_add_distrib,hD.total,Q.total];norm_num

end Capacity
end Competing
