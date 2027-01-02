module
public import Solutions.Capacity.Independent

/-! The reference chain on a labelled population and its exact count
projection. A reference power with identical rows gives independent
draws at that date from every possible initial state. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter Topology Real Finset
open scoped Classical
namespace Competing
open Capacity
variable {d : ℕ} {b : Budget} {n : ℕ} {p : V d}
namespace FinChain
variable (Q : FinChain (State d))

def clone : Arm d := ⟨fun _ => Q.mat,fun _ _ => 0⟩

theorem stochastic (hd : 0 < d) : Q.clone.Stochastic :=
  ⟨hd,fun i _ => ⟨Q.nonneg i,Q.total i⟩⟩

def population (hd : 0 < d) (b : Budget) :=
  Arm.labelledChain (Q.stochastic hd) (topK Fin.val : Pop d b → Move b)

def collected (hd : 0 < d) (b : Budget) := Arm.wChain (Q.stochastic hd) b

theorem population_P (hd : 0 < d) (x y : Pop d b) :
    (Q.population hd b).P x y = ∏ k, Q.P (x k) (y k) := rfl

theorem population_pow (hd : 0 < d) (hn : 0 < n) (x y : Pop d b) :
    ((Q.population hd b).mat^n) x y = ∏ k, (Q.mat^n) (x k) (y k) := by
  induction n,hn using Nat.le_induction generalizing x with
  | base => rw [pow_one,pow_one];rfl
  | succ m _ ih =>
    rw [pow_succ',Matrix.mul_apply]
    simp_rw [ih]
    conv_rhs =>
      enter [2,k]
      rw [pow_succ',Matrix.mul_apply]
    rw [Fintype.prod_sum (fun (k : Fin b.N) j => Q.mat (x k) j * (Q.mat^m) j (y k))]
    exact sum_congr rfl fun z _ => by rw [prod_mul_distrib];rfl

theorem collected_pow (hd : 0 < d) (n : ℕ) (g : Cell d b → ℝ) (x : Pop d b) :
    ((Q.collected hd b).T^n) g (cellOf x) =
      ((Q.population hd b).T^n) (fun y => g (cellOf y)) x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ',mul_apply_eq_comp,pow_succ',mul_apply_eq_comp]
    refine (Arm.kernel_lift (Q.stochastic hd) (legalW d b) (s := topK Fin.val) wip_counts
      (((Q.collected hd b).T^n) g) x).trans ?_
    exact congrFun (congrArg (Q.population hd b).T (funext ih)) x

theorem reset (hd : 0 < d) (hn : 0 < n) (h : ∀ i j, (Q.mat^n) i j = p j)
    (g : Cell d b → ℝ) (i : Cell d b) :
    ((Q.collected hd b).T^n) g i = ∑ x : Pop d b, iid p x * g (cellOf x) := by
  obtain ⟨x,hx⟩ := i.valid.lift
  have he : cellOf x = i := Subtype.ext hx
  rw [← he,Q.collected_pow,powers_apply]
  simp only [Q.population_pow hd hn,h,iid]

theorem collect_entry (hd : 0 < d) (i j : Cell d b) {a} (ha : Feasible b i.val a) :
    Q.clone.countStep i.val a j.val = (Q.collected hd b).P i j := by
  obtain ⟨x,u,hx,hu⟩ := ha.joint_lift
  change _ = Q.clone.countStep i.val (wCounts b i.val) j.val
  rw [← hx,← hu,← wip_counts,← Arm.count_image,← Arm.count_image]
  rfl

end FinChain

theorem Arm.cost_row {D : Arm d} (hD : D.Stochastic) (i : Cell d b) {a}
    (ha : Feasible b i.val a) (Q : FinChain (State d))
    (hr : ∀ j u, 0 < groupSize i.val a j u → ∀ k, D.P u j k = Q.P j k)
    (y : Cell d b) : D.countStep i.val a y.val = (Q.collected hD.1 b).P i y := by
  rw [← Q.collect_entry hD.1 i y ha]
  refine sum_congr rfl fun z _ => ?_
  have hh : D.drawWeight z = Q.clone.drawWeight z := by
    refine prod_congr rfl fun j _ => prod_congr rfl fun u _ => prod_congr rfl fun k _ => ?_
    exact hr j u (Nat.zero_le _ |>.trans_lt k.isLt) _
  rw [hh]

end Competing
