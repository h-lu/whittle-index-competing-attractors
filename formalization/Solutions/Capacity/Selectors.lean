module
public import Solutions.Capacity.Absorb

/-! Link stationary selector estimates to the labelled hard optimum,
the permanent adjacent swap, and the trigger-date frequency. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter Topology Real Finset
open scoped Classical
namespace Competing
open Support Candidate FinChain Capacity
variable {d : ℕ} {C : Construction d} {b : Budget} {e l : ℝ}

namespace Construction

def rRule (C : Construction d) (i : Cell d b) := byRank b C.permanentRank i.val

theorem rInj (C : Construction d) : Function.Injective C.permanentRank :=
  Fin.val_injective.comp (Equiv.swap C.C₂ C.low).injective

theorem rLegal (C : Construction d) (b : Budget) : Legal (C.rRule (b := b)) :=
  fun i => i.valid.byRank_feasible C.rInj

theorem rLoss (hg : C.arm.good) (hp : prices C) (b : Budget) :
    ∃ p, (Arm.kernel hg.1 C.rRule (C.rLegal b)).Balanced p ∧ ∀ ι : Initial d b,
      C.Vstar - C.permanent b ι = av p (C.charge C.rRule) :=
  selector_loss hg hp (C.rLegal b) (s := topK C.permanentRank) (topK_counts _ C.rInj)

theorem hLoss (hg : C.arm.good) (hp : prices C) (b : Budget) :
    ∃ (a : CountRule d b) (ha : Legal a), ∃ p, (Arm.kernel hg.1 a ha).Balanced p ∧
      ∀ ι : Initial d b, C.Vstar - C.D.hard b ι = av p (C.charge a) := by
  obtain ⟨f,u,g,h,hf,hb⟩ := Arm.count_bounds hg.1 b
  let a : CountRule d b := fun i => u i.val
  have ha : Legal a := by
    intro i
    obtain ⟨x,hx⟩ := i.valid.lift
    change Feasible b i.val (u i.val)
    rw [← hx,← hf x]
    exact move_feasible _ _
  obtain ⟨p,hp',he⟩ := selector_loss hg hp ha (s := f) hf
  refine ⟨a,ha,p,hp',fun ι => ?_⟩
  rw [← (hb.hard_limit hg.1 ι).limsup_eq]
  exact he ι

theorem action_counts (C : Construction d) (x : Pop d b) :
    activeCounts x (C.action x) = C.bRule (cellOf x) := by
  by_cases hx : C.onTrigger x
  · rw [C.action_def hx,bRule,ite_eq_left (show C.marker (cellOf x) from hx)]
    rfl
  rw [action,ite_eq_right hx,wip_counts,C.bWhittle (cellOf x) hx]
  rfl

theorem bFreq (hg : C.arm.good) (hp : pulse C) (hb : b.alpha ∈ C.J.closed)
    {G : Cell d b → Prop} (h : ∀ i, G i → ¬ C.marker i) :
    ∃ p, (C.bChain hg.1 b).Balanced p ∧ ∀ ι : Initial d b, C.dB b ι ≤ av p (miss G) := by
  obtain ⟨p,hs,hl⟩ := Arm.fixed_limits hg.1 hg.pos (C.action (b := b))
  obtain ⟨μ,hm,he⟩ := Arm.kernel_balanced hg.1 (C.bLegal b) (s := C.action) C.action_counts hs
  refine ⟨μ,hm,fun ι => ?_⟩
  rw [dB,triggered_eq,Arm.frequency,(hl ι).2.limsup_eq,av_apply,he]
  refine sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (hs.1 x)
  by_cases hx : G (cellOf x)
  · have hx' : ¬ C.onTrigger x := h _ hx
    simp [changed,hp.changes hb x,hx,hx',miss]
  simp [changed,miss,hx]
  split <;> norm_num

end Construction

namespace Capacity
variable {G : Cell d b → Prop} {n : ℕ} {Q : FinChain (State d)}

structure Bounds (C : Construction d) (b : Budget) (e : ℝ) : Prop where
  low : ∀ ι, (1-4*b.decay e)*mainTerm C b ≤ C.Vstar - C.D.hard b ι
  order : ∀ ι, C.Vstar - C.D.hard b ι ≤ C.Vstar - C.permanent b ι
  high : ∀ ι, C.Vstar - C.permanent b ι ≤ (1+4*b.decay e)*mainTerm C b

namespace Ready
variable (h : Ready C b n e l) (w : Window C Q G n (b.decay (4*e)) l (tailProb C b e))
include h w

theorem bounds (hr : Repair C G (b.decay (4*e)) (b.decay (-e)) C.rRule w.good.1 (C.rLegal b)) :
    Bounds C b e := by
  obtain ⟨a,ha,p,hp,he⟩ := Construction.hLoss w.good w.price b
  obtain ⟨r,hs,hu⟩ := Construction.rLoss w.good w.price b
  refine ⟨fun ι => (h.low w ha hp).trans_eq (he ι).symm,fun ι =>
    sub_le_sub_left (Arm.upper_le_hard w.good.1 (priority C.permanentRank) ι) _,
    fun ι => (hu ι).trans_le (h.high w _ hs hr)⟩

theorem triggered (hr : Repair C G (b.decay (4*e)) (b.decay (-e)) C.bRule w.good.1 (C.bLegal b)) :
    ∀ ι, C.Vstar - C.VB b ι ≤ (1+4*b.decay e)*mainTerm C b := by
  obtain ⟨p,hp,he⟩ := Construction.bLoss w.good w.price b
  exact fun ι => (he ι).trans_le (h.high w (C.bLegal b) hp hr)

theorem frequency (hr : Repair C G (b.decay (4*e)) (b.decay (-e)) C.bRule w.good.1 (C.bLegal b))
    (hp : pulse C) (hb : b.alpha ∈ C.J.closed) (hg : ∀ i, G i → ¬ C.marker i) :
    ∀ ι, C.dB b ι ≤ b.decay e * (3*mainTerm C b) := by
  obtain ⟨p,hs,he⟩ := Construction.bFreq w.good hp hb hg
  exact fun ι => (he ι).trans (h.leak w (C.bLegal b) hs hr)

end Ready
end Capacity
end Competing
