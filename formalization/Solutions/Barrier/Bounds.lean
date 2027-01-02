module
public import Solutions.Barrier.Wait
public import Candidates.Recovery

/-! Two-sided comparison of the mean with finite-horizon hitting probabilities.
The lower estimate uses a subsolution from the truncated first entrance law. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Filter Topology
open scoped Classical
namespace Competing
namespace FinChain.absorbing
variable {X : Type*} [Fintype X] [DecidableEq X] {Q : FinChain X} {B : X → Prop}
  (h : Q.absorbing B)
include h

omit [DecidableEq X] in
theorem block {M : ℝ} (hm : Q.duration B ≤ fun _ => M) (n : ℕ) (x : X) :
    Q.duration B x ≤ n + M * Q.avoid B n x := by
  induction n generalizing x with
  | zero => simpa [avoid] using hm x
  | succ n ih =>
    rw [h.eq x,avoid]
    split
    · simp; positivity
    have hu := Q.mono (f := Q.duration B) (g := (fun _ => (n:ℝ)) + M • Q.avoid B n) ih x
    rw [map_add,map_smul,Q.const,Pi.add_apply,Pi.smul_apply,smul_eq_mul] at hu
    push_cast
    linarith

theorem upper {x y : X} (hm : Q.duration B ≤ fun _ => Q.duration B x)
    (hy : B y) (n : ℕ) : Q.duration B x * Q.hit y n x ≤ n + 1 := by
  have hv := h.block hm (n+1) x
  push_cast at hv
  linarith [mul_le_mul_of_nonneg_left (Q.avoid_hit B hy n x) (h.nonneg x)]

theorem lower {x : X} (hx : ¬B x) {t : ℕ} {p : ℝ}
    (ha : ∀ i, Q.avoid (fun j => j = x ∨ B j) t i ≤ p)
    (ht : ∑ y, (if B y then Q.hit y (t+1) x else 0) ≤ p) :
    1 ≤ p * Q.duration B x := by
  let S := fun j => j = x ∨ B j
  let f := Q.first S B t
  let g := (fun _ => (1:ℝ)) - f
  have gx : g x = 1 := by simp [g,f,Q.first_zero S B (show S x from Or.inl rfl) hx]
  rw [← gx]
  apply h.subsolution
  · intro y hy
    simp [g,f,Q.first_eq S B hy]
  intro i hi
  unfold g
  rw [map_sub,Q.const,Pi.sub_apply,Pi.sub_apply]
  suffices Q.T f i - f i ≤ p by linarith
  by_cases he : i = x
  · subst i
    exact (sub_le_self _ ((Q.first_unit S B t).1 x)).trans ((Q.first_hit S B t x).trans ht)
  have hv := (Q.first_diff S B t i).trans (ha i)
  rw [Pi.sub_apply,first,ite_eq_right hi,ite_eq_right (show ¬ S i from not_or_intro he hi)] at hv
  exact hv

end FinChain.absorbing

variable {d : ℕ} {D : Arm d} {b : Budget} {C : Construction d}

def Cell.isIn (S : Set (V d)) (x : Cell d b) := Cell.pt x ∈ S

theorem Arm.wait_eq (hD : D.Stochastic) (S : Set (V d)) (x : Cell d b) (n : ℕ) :
    D.waitTo b S n x.val = (wChain hD b).delay (Cell.isIn S) n x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [waitTo,FinChain.delay]
    simp only [Cell.isIn,Cell.pt]
    by_cases hx : proportions b x.val ∈ S
    · simp [hx]
    simp only [hx,↓reduceIte]
    rw [← count_test D x.valid.wip_feasible (D.waitTo b S n),
      ← sum_coe_sort,FinChain.apply]
    exact congrArg (1+·) (sum_congr rfl fun i _ =>
      congrArg (D.countStep x.val (wCounts b x.val) i.val * ·) (ih i))

theorem Arm.mean_eq (hD : D.Stochastic) (S : Set (V d)) (x : Cell d b) :
    D.meanHit b S x.val = (wChain hD b).duration (Cell.isIn S) x :=
  congrArg iSup (funext (D.wait_eq hD S x))

theorem Arm.absorbing (hD : D.Stochastic) (hP : D.positive) {S : Set (V d)}
    {x : Cell d b} (hx : Cell.pt x ∈ S) :
    (wChain hD b).absorbing (Cell.isIn S) := ⟨⟨x,hx⟩,wChain_pos hD hP⟩

theorem Arm.hits (hD : D.Stochastic) {S : Set (V d)}
    (h : (wChain hD b).absorbing (Cell.isIn S)) : D.hitFinite b S := by
  obtain ⟨x,hx⟩ := h.1
  obtain ⟨M,hM⟩ := h.bounded
  refine ⟨⟨_,x.valid,hx⟩,M,fun m hm n => ?_⟩
  let y : Cell d b := ⟨m,mem_countSet.mpr hm⟩
  exact (D.wait_eq hD S y n).trans_le (hM n y)

theorem Construction.worst (hD : C.D.Stochastic) (b : Budget) :
    ∃ x : Cell d b,
      C.T₀ b = (Arm.wChain hD b).duration (Cell.isIn C.A₀) x ∧
      ∀ y : Cell d b, (Arm.wChain hD b).duration (Cell.isIn C.A₀) y ≤ C.T₀ b := by
  let f := (Arm.wChain hD b).duration (Cell.isIn C.A₀)
  obtain ⟨x,_,hx⟩ := exists_max_image univ f ⟨cellOf (fun _ => C.D₀),mem_univ _⟩
  have hg : IsGreatest {v | ∃ m, ValidCounts b m ∧ v = C.D.meanHit b C.A₀ m} (f x) := by
    refine ⟨⟨_,x.valid,(Arm.mean_eq hD C.A₀ x).symm⟩,?_⟩
    rintro _ ⟨m,hm,rfl⟩
    let y : Cell d b := ⟨m,mem_countSet.mpr hm⟩
    exact (Arm.mean_eq hD C.A₀ y).trans_le (hx y (mem_univ y))
  exact ⟨x,hg.csSup_eq,fun y => (hx y (mem_univ y)).trans_eq hg.csSup_eq.symm⟩

end Competing
