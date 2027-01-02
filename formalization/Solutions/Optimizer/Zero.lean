module
public import Solutions.Finite

/-! Characterization of a zero-slack allocation. No stationarity assumption
is needed for this part, so it also applies at individual sites of a cycle. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset
open scoped Classical
namespace Competing
open Support
variable {d : ℕ} {D : Arm d} {A : RationalArm d} {q ν : ℝ}
  {w v : Occupation d} {x y : V d}

def marg (w : Occupation d) : V d := vec fun i => ∑ a, w i a

@[simp] theorem marg_apply (w : Occupation d) (i) :
    marg w i = ∑ a, w i a := rfl

@[simp] theorem marg_priority (q : ℝ) (p : V d) :
    marg (z q p) = p := by ext; simp

theorem marg_combo (w v : Occupation d) (s t : ℝ) :
    marg (s • w + t • v) = s • marg w + t • marg v := by
  ext
  simp [sum_add_distrib,← mul_sum]

theorem Arm.feasibleLP.simplex (h : D.feasibleLP q w) : simplex (marg w) :=
  ⟨fun i => sum_nonneg (s := univ) fun a _ => h.1 i a,h.2.2.1⟩

def Arm.Tight (D : Arm d) (ν : ℝ) (w : Occupation d) : Prop :=
  ∀ i a, 0 < w i a → D.slack ν i a = 0

theorem Arm.Tight.combo (hw : D.Tight ν w) (hv : D.Tight ν v)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) : D.Tight ν (s • w + t • v) := by
  intro i a h
  change 0 < s * w i a + t * v i a at h
  by_cases hw' : 0 < w i a
  · exact hw i a hw'
  · apply hv i a
    by_contra! hv'
    exact h.not_ge (add_nonpos (mul_nonpos_of_nonneg_of_nonpos hs (not_lt.mp hw'))
      (mul_nonpos_of_nonneg_of_nonpos ht hv'))

theorem RationalArm.good.tie (h : A.good) {i : State d} {a c : Bool}
    (ha : A.real.optimalAction ν i a) (hc : A.real.optimalAction ν i c) (hne : a ≠ c) :
    A.real.index i = ν := by
  cases a <;> cases c
  · contradiction
  · exact le_antisymm ((h.2.2.1 ν i).1.mp ha) ((h.2.2.1 ν i).2.mp hc)
  · exact le_antisymm ((h.2.2.1 ν i).1.mp hc) ((h.2.2.1 ν i).2.mp ha)
  · contradiction

theorem RationalArm.good.ordered (h : A.good) (hw : A.real.Tight ν w)
    {i j : State d} (hij : i < j) (hp : 0 < w i false) (ha : 0 < w j true) : False := by
  have hi := (h.2.2.1 ν i).1.mp ((Arm.slack_iff h.1 h.standard.2.1 ..).mp (hw i false hp))
  have hj := (h.2.2.1 ν j).2.mp ((Arm.slack_iff h.1 h.standard.2.1 ..).mp (hw j true ha))
  exact (h.2.2.2 hij).not_ge (hi.trans hj)

theorem RationalArm.good.priority (h : A.good) (hw : A.real.Tight ν w)
    (hn : ∀ i a, 0 ≤ w i a) (ha : ∑ i, w i true = q) :
    z q (marg w) = w := by
  have he (i) : marg w i = w i true + w i false := Fintype.sum_bool _
  have hu (i) : w i true ≤ marg w i := (le_add_of_nonneg_right (hn i false)).trans_eq (he i).symm
  have eq (i) : Arm.allocation q (marg w) i = w i true := by
    unfold Arm.allocation
    refine le_antisymm ?_ (le_min (hu i) ?_)
    · rcases (hn i false).eq_or_lt with h0|hp
      · exact (min_le_left ..).trans_eq ((he i).trans (by rw [← h0,add_zero]))
      · refine (min_le_right ..).trans (max_le (sub_le_iff_le_add.mpr ?_) (hn i true))
        have hh : ∑ j ∈ insert i (Iio i), w j true = ∑ j, w j true := by
          refine sum_subset (subset_univ _) fun j _ hj => ?_
          rw [insert_Iio,mem_Iic,not_le] at hj
          exact (hn j true).eq_or_lt.elim Eq.symm (fun h' => (h.ordered hw hj hp h').elim)
        rw [sum_insert (by simp),ha] at hh
        rw [← hh]
        exact add_le_add le_rfl (sum_le_sum fun _ _ => hu _)
    · rcases (hn i true).eq_or_lt with h0|hp
      · rw [← h0]; exact le_max_right ..
      · have hh := sum_le_sum_of_subset_of_nonneg
          (subset_univ (insert i (Iio i))) (f := fun j => w j true) (fun j _ _ => hn j true)
        rw [sum_insert (by simp),ha] at hh
        refine (le_sub_iff_add_le.mpr ?_).trans (le_max_left ..)
        refine le_trans (le_of_eq (congrArg (w i true + ·) (sum_congr rfl ?_))) hh
        intro j hj
        rw [he]
        have h0 : w j false = 0 := (hn j false).eq_or_lt.elim Eq.symm
          (fun h' => (h.ordered hw (mem_Iio.mp hj) h' hp).elim)
        rw [h0,add_zero]
  funext i a
  cases a
  · rw [priority_false,eq,he,add_sub_cancel_left]
  · exact eq i

theorem RationalArm.good.fixed_of_tight (h : A.good) (hq : q ∈ Set.Ioo (0:ℝ) 1)
    (hw : A.real.feasibleLP q w) (ht : A.real.Tight ν w) :
    A.real.Fixed q (marg w) := by
  refine ⟨hq.1,hq.2,hw.simplex,?_⟩
  ext i
  rw [Arm.fluid_apply,h.priority ht hw.1 hw.2.2.2,marg_apply,hw.2.1 i]

end Competing
