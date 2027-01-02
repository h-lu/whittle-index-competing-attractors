module
public import Solutions.Copies.Ready

/-! The two lag types transmit sums of actual copy readings. A
self-term uses the average with the receiving copy deleted. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset
open scoped Classical
namespace Competing.Calendar.Circuit
variable {X : Type} [Fintype X] (C : Circuit X)

def avg (v : Fin C.n → ℝ) (x : X) :=
  (∑ i ∈ C.pool x, v i) / C.number x

def feed (v : Fin C.n → ℝ) (x : X) (j : Fin C.n) :=
  (∑ i ∈ C.senders x j, v i) / (C.senders x j).card

def send (v : Fin C.n → ℝ) (j : Fin C.n) (d : Bool) :=
  ∑ i, C.edgeValue i j d * v i

def weighted (v : X → ℝ) (y) (d) := ∑ x, C.coef x y d * v x

def clone (v : X → ℝ) (i : Fin C.n) := v (C.group i)

theorem feed_ne (v) {x j} (h : C.group j ≠ x) : C.feed v x j = C.avg v x := by
  rw [feed,avg,C.unchanged h,pool_size]

theorem avg_clone (v) (x) : C.avg (C.clone v) x = v x := by
  have he : ∑ i ∈ C.pool x, C.clone v i = ∑ _ ∈ C.pool x, v x :=
    sum_congr rfl fun i hi => congrArg v (C.mem_pool.mp hi)
  have hp : 0 < (C.number x:ℝ) := by exact_mod_cast C.positive x
  rw [avg,he,sum_const,nsmul_eq_mul,pool_size,mul_div_cancel_left₀ _ hp.ne']

theorem feed_clone (v) (x j) (hp : 0 < (C.senders x j).card) :
    C.feed (C.clone v) x j = v x := by
  have he : ∑ i ∈ C.senders x j, C.clone v i = ∑ _ ∈ C.senders x j, v x :=
    sum_congr rfl fun i hi => congrArg v (C.eligible.mp hi).2
  rw [feed,he,sum_const,nsmul_eq_mul,mul_div_cancel_left₀ _ (by positivity)]

theorem signal (v j d) : C.send v j d =
    C.weighted (fun x => C.feed v x j) (C.group j) d := by
  rw [send,C.partition,weighted]
  refine sum_congr rfl fun x _ => ?_
  have hs : ∑ i ∈ C.pool x, (C.edgeValue i j d:ℝ)*v i =
      ∑ i ∈ C.senders x j, (C.part x j d:ℝ)*v i := by
    rw [← sum_subset (s₂ := C.pool x) (erase_subset j _)
      (f := fun i => (C.edgeValue i j d:ℝ)*v i) (by
        intro i hi he
        have hh : i = j := of_not_not fun h => he (mem_erase.mpr ⟨h,hi⟩)
        simp [hh,edgeValue])]
    refine sum_congr rfl fun i hi => ?_
    have he := C.eligible.mp hi
    rw [edgeValue,ite_eq_right he.1,he.2]
  rw [hs,← mul_sum,part,feed]
  push_cast;ring

theorem receivers (v j d) :
    C.send v j d = C.weighted (C.avg v) (C.group j) d +
      C.coef (C.group j) (C.group j) d * (C.feed v (C.group j) j - C.avg v (C.group j)) := by
  rw [C.signal,weighted,weighted,← sub_eq_iff_eq_add',← sum_sub_distrib,sum_eq_single (C.group j)]
  · ring
  · intro x _ hx;rw [C.feed_ne _ hx.symm,sub_self]
  simp

variable {C}
namespace Valid
variable (h : C.Valid)
include h

omit h in
theorem more {x} (hx : x ≠ C.fire) : 101 ≤ C.number x := by
  rw [number,ite_eq_right hx]
  have := C.large
  have := C.abundance_bound
  split <;> omega

theorem cloned (v j d) : C.send (C.clone v) j d = C.weighted v (C.group j) d := by
  rw [C.signal,weighted,weighted]
  refine sum_congr rfl fun x _ => ?_
  by_cases hx : x = C.fire
  · rw [hx,h.terminal,Rat.cast_zero,zero_mul,zero_mul]
  have := more hx
  have := C.minimum x j
  rw [C.feed_clone v x j (by omega)]

omit h in
theorem exclusion (v : Fin C.n → ℝ) {j} (hj : C.group j ≠ C.fire) :
    let x := C.group j
    ((C.number x:ℝ)-1)*C.feed v x j = (C.number x:ℝ)*C.avg v x - v j := by
  have hm := more hj
  have hu : 0 < ((C.senders (C.group j) j).card:ℝ) := by rw [removed];exact_mod_cast (show 0 < C.number (C.group j) - 1 by omega)
  have hp : 0 < (C.number (C.group j):ℝ) := by positivity
  have h1 : (C.number (C.group j):ℝ)-1 = (C.senders (C.group j) j).card := by
    rw [removed,Nat.cast_sub (by omega),Nat.cast_one]
  dsimp only
  rw [h1,feed,avg,mul_div_cancel₀ _ hu.ne',mul_div_cancel₀ _ hp.ne',senders,
    sum_erase_eq_sub (by simp)]

omit h in
theorem robust {v : Fin C.n → ℝ} {j} (hj : C.group j ≠ C.fire) {e : ℝ}
    (hv : |C.avg v (C.group j) - v j| ≤ e) :
    |C.feed v (C.group j) j - C.avg v (C.group j)| ≤ e / 100 := by
  have h1 := exclusion v hj
  dsimp only at h1
  have hh : 100 ≤ (C.number (C.group j):ℝ)-1 := by
    have he : (101:ℝ) ≤ C.number (C.group j) := by exact_mod_cast more hj
    linarith
  have hr : ((C.number (C.group j):ℝ)-1) *
      (C.feed v (C.group j) j - C.avg v (C.group j)) = C.avg v (C.group j) - v j := by
    linarith
  rw [← hr,abs_mul,abs_of_pos (by linarith : 0 < (C.number (C.group j):ℝ)-1)] at hv
  exact (le_div_iff₀' (by norm_num)).mpr
    ((mul_le_mul_of_nonneg_right hh (abs_nonneg _)).trans hv)

end Valid
end Competing.Calendar.Circuit
