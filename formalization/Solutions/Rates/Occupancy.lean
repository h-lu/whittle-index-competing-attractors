module
public import Solutions.Passage.Hitting
public import Solutions.Algorithms.Atom

/-! Stationary count weights and two finite-time occupation inequalities.
The chain need not start in equilibrium in the definition of an atom. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset
open scoped Classical
namespace Competing
namespace FinChain
variable {X : Type*} [Fintype X] [DecidableEq X] {Q : FinChain X} {μ : X → ℝ}

omit [DecidableEq X] in
theorem Balanced.le_one (h : Q.Balanced μ) (x) : μ x ≤ 1 :=
  (single_le_sum (f := μ) (fun j _ => h.1 j) (mem_univ x)).trans_eq h.2.1

theorem Balanced.hit_le (h : Q.Balanced μ) (x y : X) (t : ℕ) :
    μ x * Q.hit y t x ≤ t * μ y := by
  have hu (n : ℕ) : ∑ i, μ i * Q.hit y n i ≤ n * μ y := by
    induction n with
    | zero => simp [hit]
    | succ n ih =>
      let v := fun i => if i = y then 1 else Q.hit y n i
      change ∑ i, μ i * Q.T v i ≤ _
      rw [h.2.2 v,Nat.cast_succ,add_mul,one_mul]
      have hl (i) : μ i * v i ≤ μ i * Q.hit y n i + if i = y then μ y else 0 := by
        by_cases hi : i = y
        · simp [v,hi,mul_nonneg (h.1 y) (Q.hit_nonneg ..)]
        · simp [v,hi]
      exact (sum_le_sum fun i _ => hl i).trans
        (by rw [sum_add_distrib]; simpa using add_le_add_left ih (μ y))
  exact (single_le_sum (f := fun i => μ i * Q.hit y t i) (fun i _ =>
    mul_nonneg (h.1 i) (Q.hit_nonneg ..)) (mem_univ x)).trans (hu t)

theorem Balanced.drift (h : Q.Balanced μ) {u r : X → ℝ} (hu : ∀ i, 0 ≤ u i)
    (hr : ∀ i, 0 ≤ r i) (ht : ∀ i, Q.T u i ≤ u i + r i) {x y : X}
    (hx : u x = 0) (hy : u y = 1) (t : ℕ) :
    μ x * Q.hit y t x ≤ t * ∑ i, μ i * r i := by
  have hu' (n : ℕ) : ∃ v : X → ℝ, (∀ i, 0 ≤ v i) ∧ (∀ i, Q.hit y n i ≤ u i + v i) ∧
      (∑ i, μ i * v i) = n * ∑ i, μ i * r i := by
    induction n with
    | zero => exact ⟨fun _ => 0,fun _ => le_rfl,fun i => by simpa [hit] using hu i,by simp⟩
    | succ n ih =>
      obtain ⟨v,hv,hs,he⟩ := ih
      have hv' : 0 ≤ Q.T v := (map_zero Q.T).symm.le.trans (Q.mono hv)
      refine ⟨fun i => Q.T v i + r i,fun i => add_nonneg (hv' i) (hr i),fun i => ?_,?_⟩
      · have hm : (fun z => if z = y then 1 else Q.hit y n z) ≤ u + v := by
          intro z
          simp only [Pi.add_apply]
          by_cases h' : z = y
          · simp [h',hy,hv]
          simpa [h'] using hs z
        have hh := Q.mono hm i
        rw [map_add,Pi.add_apply] at hh
        exact hh.trans (by linarith [ht i])
      simp only [mul_add,sum_add_distrib,h.2.2,he,Nat.cast_succ,add_mul,one_mul]
  obtain ⟨v,hv,hs,he⟩ := hu' t
  exact (mul_le_mul_of_nonneg_left (show Q.hit y t x ≤ v x by simpa [hx] using hs x)
    (h.1 x)).trans ((single_le_sum (f := fun i => μ i * v i) (fun i _ =>
      mul_nonneg (h.1 i) (hv i)) (mem_univ x)).trans_eq he)

end FinChain
variable {d : ℕ} {D : Arm d} {b : Budget}

def cellOf (x : Pop d b) : Cell d b := ⟨counts x,mem_countSet.mpr (counts_valid x)⟩
def Arm.massAt (D : Arm d) (ι : Initial d b) (x : Cell d b) := D.atom b ι x.val

theorem Arm.atom_lift {ι : Initial d b} {p : Pop d b → ℝ}
    (hp : ∀ S : Counts d → Prop, D.μ b ι S = ∑ x, p x * (if S (counts x) then 1 else 0))
    (r : Cell d b → ℝ) : ∑ i, D.massAt ι i * r i = ∑ x, p x * r (cellOf x) := by
  simp only [massAt,atom,hp,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_eq_single (cellOf x)]
  · simp [cellOf]
  · intro i _ hne
    have h : counts x ≠ i.val := fun e => hne (Subtype.ext e.symm)
    simp [h]
  · simp

theorem Arm.atom_balanced (hD : D.Stochastic) (ι : Initial d b) :
    (wChain hD b).Balanced (D.massAt ι) := by
  obtain ⟨p,hp,_,hm⟩ := wip_stationary hD ι
  have hl := atom_lift (fun S => (hm S).1)
  refine ⟨fun i => ?_,by simpa [hp.2.1] using hl (fun _ => 1),fun r => ?_⟩
  · rw [massAt,atom,(hm _).1]
    exact sum_nonneg fun i _ => mul_nonneg (hp.1 i) (by split <;> norm_num)
  rw [hl,hl,← hp.2.2 (fun x => r (cellOf x))]
  refine sum_congr rfl fun x _ => congrArg (p x * ·) ?_
  rw [FinChain.apply,FinChain.apply]
  change ∑ j : Cell d b, D.countStep (counts x) (wCounts b (counts x)) j.val * r j =
    ∑ y, D.step x (topK Fin.val x) y * r (cellOf y)
  rw [← wip_counts x]
  simp_rw [← count_image, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [sum_eq_single (cellOf y)]
  · simp [cellOf]
  · intro i _ hne
    have h : counts y ≠ i.val := fun e => hne (Subtype.ext e.symm)
    simp [h]
  · simp

end Competing
