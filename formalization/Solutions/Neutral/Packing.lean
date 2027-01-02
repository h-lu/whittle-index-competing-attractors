module
public import Solutions.Neutral.Anchor

/-! Instantiate the neutral-state and common-row conditions with the
numbered word construction. The controller at the reference split has
literally identical action rows. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset
open scoped Classical
namespace Competing.Memory
open Node Mass
variable {m p : ℕ}

structure Tuning (m p : ℕ) where
  J : Segment
  I : Segment
  center : QVec (size m p)
  radius : ℚ
  triggerRadius : ℚ
  L : ℕ
  land : ℕ
  covariance : QCov

namespace Hardware
variable (A : Hardware m p)

def pack (v : QVec (size m p)) (T : Tuning m p) : Construction (size m p) :=
  ⟨A.arm v,T.J,T.I,A.πQ,T.center,T.radius,T.triggerRadius,D₀ m p,C₁ m p,C₂ m p,
    low m p,T.L,T.land,T.covariance⟩

theorem adjacent (v T) : (A.pack v T).adjacent := neighbors ..

theorem ctrl_before {i j : Ctrl m} (h : i < j) :
    num (ctrl i : Node m p) < num (ctrl j) := order key (Nat.add_lt_add_left h 3)

theorem ctrl_ref (i : Ctrl m) : ref i = true ↔ num (ctrl i : Node m p) ≤ D₀ m p := by
  simpa only [above] using above_iff (ctrl i : Node m p)

namespace Legal
variable {A} {v : QVec (size m p)} (h : A.Legal) {T : Tuning m p}
include h

theorem basic (hs : A.slopes) (hv : StrictAnti v) (hz : v (D₀ m p) = 0) (T : Tuning m p) :
    (A.pack v T).basic h.Q := by
  intro i a hi j
  obtain ⟨x,rfl⟩ := num.surjective i
  have hd := h.valid hs hv
  have ht := (Arm.slack_iff hd.stoch hd.recurs 0 _ _).mp hi
  have hu : (A.design v).v (D₀ m p) = 0 := by simp [Pricing.Design.v,design,hz]
  rw [← h.Q_row v]
  change (A.arm v).real.P a (num x) j = (A.arm v).real.P (normal (num.symm (num x))) (num x) j
  rw [Equiv.symm_apply_apply]
  cases x with
  | ctrl i =>
    rw [normal]
    rcases lt_trichotomy i (d0 m) with hl|he|hr
    · have hx : 0 < (A.design v).v (num (ctrl i)) :=
        hu.symm.trans_lt (hd.strict (ctrl_before hl))
      have ha : a = true := by
        cases a
        · exact (hx.not_ge ((hd.actions ..).1.mp ht)).elim
        rfl
      rw [ha,ref,decide_eq_true hl.le]
    · subst i
      have he : (A.arm v).real.P true (D₀ m p) j = (A.arm v).real.P false (D₀ m p) j := by
        simp only [D₀,RationalArm.real,arm,Pricing.Design.arm,design,Equiv.symm_apply_apply,h.neutral_step]
      rw [ref,decide_eq_true le_rfl]
      cases a
      · exact he.symm
      rfl
    have hx : (A.design v).v (num (ctrl i)) < 0 := (hd.strict (ctrl_before hr)).trans_eq hu
    have ha : a = false := by
      cases a
      · rfl
      exact (hx.not_ge ((hd.actions ..).2.mp ht)).elim
    rw [ha,ref,decide_eq_false hr.not_ge]
  | _ =>
    simp only [RationalArm.real,arm,Pricing.Design.arm,design,Equiv.symm_apply_apply,step,go]

theorem anchor (hs : A.slopes) (hv : StrictAnti v) (hz : v (D₀ m p) = 0)
    (hj : T.J.nontrivial) (hr : 0 < T.radius)
    (hh : ∀ q ∈ T.J.closed, before A.π (D₀ m p) + T.radius < q ∧
      q + T.radius < through A.π (D₀ m p)) :
    Anchor (A.pack v T) h.Q (p+2) A.ρ := by
  have hh' : (A.arm v).real.index (D₀ m p) = 0 := by
    rw [(h.realize hs hv).2.2,hz,Rat.cast_zero]
  refine ⟨(h.valid hs hv).good,hh',h.basic hs hv hz T,h.simplex,h.π_pos,h.invariant_mean,
    h.contraction,?_,by omega,h.reset_power,hj,hr,hh⟩
  rw [← Rat.cast_one (α := ℝ)]
  exact Rat.cast_le.mpr (sub_le_self _ (mul_nonneg (by norm_num) h.eps.le))

end Legal
end Hardware
end Competing.Memory
