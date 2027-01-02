module
public import Solutions.Capacity.Order

/-! Exact expectation under independent draws. Grouping the labelled
population by the subset above the cutoff gives the frozen binomial sum. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter Topology Real Finset
open scoped Classical
namespace Competing
namespace Capacity
variable {d : ℕ} {b : Budget} {p : V d}

def iid (p : V d) (x : Pop d b) := ∏ k, p (x k)
def group (S : Finset (State d)) (x : Pop d b) := univ.filter (fun k => x k ∈ S)

theorem iid_total (hp : simplex p) (b : Budget) : ∑ x : Pop d b, iid p x = 1 := by
  unfold iid
  rw [← Fintype.prod_sum (fun (_ : Fin b.N) i => p i)]
  simp [show ∑ i, p i = 1 from hp.2]

theorem iid_group (hp : simplex p) (S : Finset (State d)) (A : Finset (Fin b.N)) :
    ∑ x : Pop d b with group S x = A, iid p x =
      (∑ i ∈ S, p i)^A.card * (1 - ∑ i ∈ S, p i)^(b.N-A.card) := by
  let f := fun (k : Fin b.N) (i : State d) => if (i ∈ S ↔ k ∈ A) then p i else 0
  have hv (x : Pop d b) : (∏ k, f k (x k)) = if group S x = A then iid p x else 0 := by
    unfold f iid
    rw [prod_ite_zero]
    have h : (∀ i ∈ (univ : Finset (Fin b.N)), x i ∈ S ↔ i ∈ A) ↔ group S x = A := by
      simp only [group,Finset.ext_iff,mem_filter,mem_univ,true_and,forall_const]
    simp only [h]
  have hh (k) : ∑ i, f k i = if k ∈ A then ∑ i ∈ S, p i else 1 - ∑ i ∈ S, p i := by
    by_cases hk : k ∈ A
    · simp [f,hk]
    simp only [f,hk,iff_false,ite_false,← sum_filter]
    have h := sum_filter_add_sum_filter_not univ (· ∈ S) p.ofLp
    simp only [filter_mem_eq_inter,univ_inter,show ∑ i, p i = 1 from hp.2] at h
    linarith
  rw [sum_filter]
  simp_rw [← hv]
  rw [← Fintype.prod_sum]
  simp_rw [hh]
  rw [prod_ite (fun _ => ∑ i ∈ S, p i) (fun _ => 1 - ∑ i ∈ S, p i)]
  have he : univ.filter (fun i => i ∉ A) = univ \ A := by ext;simp
  rw [filter_mem_eq_inter,univ_inter,he,prod_const,prod_const,card_sdiff_of_subset (subset_univ _),
    card_univ,Fintype.card_fin]

theorem binomial (hp : simplex p) (S : Finset (State d)) (b : Budget) (f : ℕ → ℝ) :
    (∑ x : Pop d b, iid p x * f (group S x).card) =
      ∑ j ∈ range (b.N+1), f j * bin b.N (∑ i ∈ S, p i) j := by
  let g := fun n => ((∑ i ∈ S, p i)^n * (1 - ∑ i ∈ S, p i)^(b.N-n)) * f n
  rw [← sum_fiberwise_of_maps_to (g := group S) (t := (univ : Finset (Fin b.N)).powerset)
    (fun _ _ => mem_powerset.mpr (subset_univ _))]
  refine Eq.trans (b := ∑ A ∈ (univ : Finset (Fin b.N)).powerset, g A.card) ?_ ?_
  · apply sum_congr rfl
    intro A _
    change _ = _ * f A.card
    rw [← iid_group hp S A,sum_mul]
    exact sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]
  rw [sum_powerset_apply_card,card_univ,Fintype.card_fin]
  refine sum_congr rfl fun j _ => ?_
  rw [nsmul_eq_mul]
  unfold bin g
  ring

theorem group_card (S : Finset (State d)) (x : Pop d b) :
    ∑ j ∈ S, counts x j = (group S x).card := by
  simp only [counts,group,card_filter]
  rw [sum_comm]
  simp

end Capacity

namespace Construction
open Capacity
variable {d : ℕ} {C : Construction d} {b : Budget}

def seats (C : Construction d) (m : Counts d) := ∑ i ∈ Iic C.D₀, m i
def short (C : Construction d) (i : Cell d b) : ℝ := ((b.K-C.seats i.val : ℕ):ℝ)/b.N

theorem iid_shortage (h : simplex C.π) (b : Budget) :
    (∑ x : Pop d b, iid C.π x * C.short (cellOf x)) = C.shortage b := by
  have he (x : Pop d b) : C.short (cellOf x) =
      ((b.K-(group (Iic C.D₀) x).card:ℕ):ℝ)/b.N := by
    simp [short,seats,cellOf,group_card]
  simp_rw [he]
  rw [binomial h (Iic C.D₀) b (fun j => ((b.K-j:ℕ):ℝ)/b.N),shortage,sum_div]
  refine sum_congr rfl fun i _ => ?_
  unfold bin a
  ring

end Construction
end Competing
