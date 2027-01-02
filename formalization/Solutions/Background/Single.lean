module
public import Solutions.Background.Counts

/-! The exact isolated feedback on one residue, in units of Nε. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Function
open scoped Classical
namespace Competing

open Memory Memory.Node Colony
namespace Background
variable {m p N K t u : ℕ} {P : Plan m p}

open Calendar
variable {n d a T : ℕ} {B : Board n} {ε : ℚ} {θ : Trim n} {η : ℝ}
  {x : Row (2*n) (memory n) N} {z : Film (2*n) (memory n) N}
  {init : Bool}

local notation "A" => B.table.make ε θ
local notation "R" => Colony.residue n d

theorem only_C (hu : R t)
    (k : Step n) (ht : Calendar.span n ≤ t)
    (x : Row (2*n) (memory n) N) (a : ℕ) (init : Bool) (K : ℕ) :
    let u := back t k
    let c := policy R a init K u x
    delivered A k x c / mass A N =
      if k ∈ samples n then -(B.α:ℝ) * service A x c else 0 := by
  let u := back t k
  let c := policy R a init K u x
  let w := if k ∈ samples n then -(B.α:ℝ) else 0
  have he (i) :
      (changeAt A k (c i) (x i) : ℝ) = if lane (x i) ∧ c i then w else 0 := by
    unfold c policy
    cases x i with
    | ctrl j =>
      rw [lane_ctrl,changeAt,normal]
      by_cases hr : R u
      · by_cases hj : ref j = false
        · have hs : Calendar.residue k = 0 := aligned hr (by
            change R (back t k + ticks k)
            rw [(back_bounds t k ht).2.2];exact hu)
          have ha : (A).line j k = if k ∈ samples n then -B.α else 0 :=
            control_lag B j hj k hs
          simp only [hj,hr,true_and,ite_true,ha]
          cases (if u < a then init else take K x i) <;> simp [w,apply_ite Rat.cast]
        simp [hj]
      simp [hr,w]
    | _ => simp [changeAt,lane_iff]
  dsimp only
  change (∑ i, (changeAt A k (c i) (x i) : ℝ)) / _ = _
  simp only [he,← sum_filter,sum_const,nsmul_eq_mul,service,cohort,filter_filter,c,u]
  unfold w;split <;> ring

def served (P : Plan m p) (π : Colony.Rule m p N) (X : Path m p N) :=
  fun t => service P (X t) (π t (X t))

theorem echo_eq (hu : R t) (ht : Calendar.span n ≤ t)
    (X : Path (2*n) (memory n) N) (a : ℕ) (init : Bool) (K : ℕ) :
    let π := policy R a init K
    echo A π X t = -(1+2*(B.δ:ℝ))*Calendar.mean n (served A π X) t := by
  dsimp only [echo]
  have h : ∀ k : Step n, t - (k.val + 1) = back t k := fun _ => rfl
  simp only [h,only_C (ε := ε) (θ := θ) (B := B) hu _ ht,← sum_filter,
    filter_mem_eq_inter,univ_inter,← mul_sum]
  rw [Schedule.α,Calendar.mean]
  push_cast
  unfold served
  ring

theorem served_eq {r : ℕ → Prop} (hr : r t)
    (X : Path m p N) (a : ℕ) (b : Bool) (K) :
    served P (policy r a b K) X t =
      if t < a then (if b then cap P (X t) else 0) else useC P K (X t) := by
  have he (i) (hi : i ∈ cohort (X t)) :
      policy r a b K t (X t) i = if t < a then b else take K (X t) i :=
    ite_eq_left ⟨hr,(cohort_iff _ _).mp hi⟩
  rw [served,service,filter_congr (fun i hi => iff_of_eq (congrArg (· = true) (he i hi)))]
  cases b <;> by_cases h : t < a <;> simp [h,cap,useC,service]

theorem Good.single (h : Good A η T z) (hb : B.Built ε θ)
    (ht : memory n + 2 ≤ t) (hu : t ≤ T) (hr : R t) (hn : 0 < N)
    (x : Row (2*n) (memory n) N) (a : ℕ) (b : Bool) (K) :
    let π := policy R a b K
    let X := showAt A π x z
    |signal A K (X t) - ((B.δ:ℝ) - (B.apparatus ε θ).β ((K:ℝ)/N)
      - (1+2*(B.δ:ℝ))*Calendar.mean n (served A π X) t + Z A z t)| ≤ η := by
  have ha := hb.valid.fits.admissible hb.slow hb.trim
  have hs := h.reading ht hu ha hn (isolated_regular R a b K) x K
  dsimp only at hs ⊢
  have he : (A).device.offset (A).excess = B.δ := hb.offset
  rw [he,echo_eq hr (by rw [span_eq];omega),neg_mul,← sub_eq_add_neg] at hs
  exact hs

end Background
end Competing
