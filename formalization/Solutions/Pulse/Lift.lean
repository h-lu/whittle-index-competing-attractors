module
public import Solutions.Pulse.Occupation

/-! Projection of a fixed selector with prescribed active counts. This
identity transports both the stationary equation and the exact loss. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter Topology Finset Real
open scoped Classical
namespace Competing
open Support Candidate
variable {d : ℕ} {C : Construction d} {D : Arm d} {b : Budget} {a : CountRule d b}
  {s : Pop d b → Move b}

theorem Arm.kernel_pos (hD : D.Stochastic) (hp : D.positive) (ha : Legal a) (i j : Cell d b) :
    0 < (kernel hD a ha).P i j := by
  obtain ⟨x,u,hx,hu⟩ := (ha i).joint_lift
  obtain ⟨y,hy⟩ := j.valid.lift
  change 0 < D.countStep i.val (a i) j.val
  rw [← hx,← hu,← count_image]
  exact sum_pos' (fun w _ => ite_nonneg (step_nonneg hD ..) le_rfl)
    ⟨y,mem_univ _,by rw [ite_eq_left hy];exact prod_pos fun k _ => hp _ _ _⟩

theorem Arm.kernel_lift (hD : D.Stochastic) (ha : Legal a)
    (he : ∀ x, activeCounts x (s x) = a (cellOf x)) (g : Cell d b → ℝ) (x : Pop d b) :
    (kernel hD a ha).T g (cellOf x) = (labelledChain hD s).T (fun y => g (cellOf y)) x := by
  rw [FinChain.apply,FinChain.apply]
  change ∑ j : Cell d b, D.countStep (counts x) (a (cellOf x)) j.val * g j =
    ∑ y, D.step x (s x) y * g (cellOf y)
  rw [← he x]
  simp_rw [← count_image,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [sum_eq_single (cellOf y)]
  · simp [cellOf]
  · intro i _ hne
    have h : counts y ≠ i.val := fun e => hne (Subtype.ext e.symm)
    simp [h]
  · simp

theorem Arm.kernel_balanced (hD : D.Stochastic) (ha : Legal a)
    (he : ∀ x, activeCounts x (s x) = a (cellOf x))
    {p} (hp : (labelledChain hD s).Balanced p) :
    ∃ μ, (kernel hD a ha).Balanced μ ∧ ∀ g : Cell d b → ℝ,
      ∑ i, μ i * g i = ∑ x, p x * g (cellOf x) := by
  let μ := fun i => ∑ x, if cellOf x = i then p x else 0
  have ht (g : Cell d b → ℝ) : ∑ i, μ i * g i = ∑ x, p x * g (cellOf x) := by
    simp only [μ,sum_mul,ite_mul,zero_mul]
    rw [sum_comm]
    simp
  refine ⟨μ,⟨fun i => sum_nonneg fun x _ => ite_nonneg (hp.1 x) le_rfl,
    by simpa [hp.2.1] using ht (fun _ => 1),fun g => ?_⟩,ht⟩
  rw [ht,ht,← hp.2.2 (fun x => g (cellOf x))]
  exact sum_congr rfl fun x _ => congrArg (p x * ·) (kernel_lift hD ha he g x)

theorem Construction.selector_loss (hg : C.arm.good) (hp : prices C) (ha : Legal a)
    (he : ∀ x, activeCounts x (s x) = a (cellOf x)) :
    ∃ μ, (Arm.kernel hg.1 a ha).Balanced μ ∧ ∀ ι : Initial d b,
      C.Vstar - C.D.upper (deterministic s) ι =
        ∑ i : Cell d b, μ i * C.D.countCost b i.val (a i) := by
  obtain ⟨p,hs,hl⟩ := Arm.fixed_limits hg.1 hg.pos s
  obtain ⟨μ,hm,hh⟩ := Arm.kernel_balanced hg.1 ha he hs
  refine ⟨μ,hm,fun ι => ?_⟩
  rw [Arm.upper,(hl ι).1.limsup_eq,hh (fun i => C.D.countCost b i.val (a i))]
  have hcost (x) : C.D.countCost b (cellOf x).val (a (cellOf x)) =
      C.Vstar - C.D.reward x (s x) +
        (C.D.averageBias 0 x - (Arm.labelledChain hg.1 s).T (C.D.averageBias 0) x) := by
    rw [← he x,Arm.countCost_eq]
    change C.D.chargeCost 0 x (s x) = _
    rw [Arm.chargeCost_eq hg.1,hp.2.2.2.1,zero_mul,add_zero]
    rfl
  simp only [hcost,mul_add,mul_sub,sum_add_distrib,sum_sub_distrib,hs.2.2,sub_self,add_zero,
    ← sum_mul,hs.2.1,one_mul]

theorem Construction.bLoss (hg : C.arm.good) (hp : prices C) (b : Budget) :
    ∃ μ, (C.bChain hg.1 b).Balanced μ ∧ ∀ ι : Initial d b,
      C.Vstar - C.VB b ι = ∑ i : Cell d b, μ i * C.D.countCost b i.val (C.bRule i) := by
  simp only [VB,triggered_eq]
  refine selector_loss hg hp (C.bLegal b) (s := C.action) ?_
  intro x
  by_cases hx : C.onTrigger x
  · rw [C.action_def hx,bRule,ite_eq_left (show C.marker (cellOf x) from hx)]
    rfl
  rw [action,ite_eq_right hx,wip_counts,C.bWhittle (cellOf x) hx]
  rfl

end Competing
