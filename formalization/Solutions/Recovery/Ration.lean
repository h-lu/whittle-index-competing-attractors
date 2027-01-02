module
public import Solutions.Recovery.Stationary

/-! Prefix rationing on every supported path, including arbitrary sequences
of observations. The frequency is the upper limit of expected counts. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Filter Topology
open scoped Classical
namespace Competing
open Support
variable {d : ℕ} {D : Arm d} {b : Budget} {C : Construction d}
  {ι : Initial d b} {δ : ℝ} {f : Pop d b → Move b} {σ : Policy d b}

theorem dates_step (p : Past d b) (x : Pop d b) (a : Move b) :
    dates ((x,a)::p) = if intervention x a then dates p + 1 else dates p := by
  by_cases ha : intervention x a <;> simp [dates,ha]

theorem dates_succ (p : Past d b) (x : Pop d b) (a : Move b) :
    (dates ((x,a)::p) : ℝ) = dates p + changed x a := by
  simp only [dates_step,changed]
  split <;> simp

def ration (δ : ℝ) (f : Pop d b → Move b) : Policy d b := fun p x =>
  if dates p + 1 ≤ ⌊((p.length:ℝ)+1) * δ⌋₊ then PMF.pure (f x)
  else PMF.pure (topK Fin.val x)

theorem Construction.limited_eq (C : Construction d) (δ : ℝ) (b : Budget) :
    (C.limited δ : Policy d b) = ration δ C.action := by
  funext p x
  simp only [limited,ration,action]
  split_ifs <;> simp_all

theorem ration.used {p : Past d b} {x : Pop d b} {a : Move b}
    (ha : a ∈ (ration δ f p x).support) (he : intervention x a) : a = f x := by
  unfold ration at ha
  split at ha
  · simpa using ha
  have hx : a = topK Fin.val x := by simpa using ha
  exact (he (hx ▸ wip_counts x)).elim

theorem ration.prefix (hδ : 0 ≤ δ) (p : Past d b) (hp : follows (ration δ f) p) :
    dates p ≤ ⌊(p.length:ℝ)*δ⌋₊ := by
  induction p with
  | nil => simp [dates]
  | cons z p ih =>
    obtain ⟨x,a⟩ := z
    rw [follows] at hp
    obtain ⟨hm,ha⟩ := hp
    have hu := (ih hm).trans (Nat.floor_mono (mul_le_mul_of_nonneg_right
      (show (p.length:ℝ) ≤ p.length+1 by linarith) hδ))
    rw [dates_step,List.length_cons,Nat.cast_succ]
    split
    next he =>
      unfold ration at ha
      split at ha
      · assumption
      have hx : a = topK Fin.val x := by simpa using ha
      exact (he (hx ▸ wip_counts x)).elim
    exact hu

namespace Arm

theorem expect_on (hD : D.Stochastic) (σ : Policy d b) (ι : Initial d b) (n : ℕ)
    {g g' : Past d b → Pop d b → ℝ}
    (hh : ∀ p, follows σ p → p.length = n → ∀ x, g p x ≤ g' p x) :
    D.expect σ ι n g ≤ D.expect σ ι n g' := by
  have ht (k : ℕ) (p : Past d b) (hp : follows σ p) (he : p.length+k = n) (x) :
      D.run σ g k p x ≤ D.run σ g' k p x := by
    induction k generalizing p x with
    | zero => exact hh p hp he x
    | succ k ih =>
      rw [run,run]
      exact pmf_mono _ fun a ha => sum_le_sum fun y _ =>
        mul_le_mul_of_nonneg_left
          (ih ((x,a)::p) ⟨hp,ha⟩ (by rw [List.length_cons]; omega) y) (step_nonneg hD ..)
  exact pmf_mono ι fun x _ => ht n [] trivial (Nat.zero_add _) x

theorem frequency_dates (hD : D.Stochastic) (σ : Policy d b) (ι : Initial d b) (n : ℕ) :
    D.frequencyAverage σ ι n = D.expect σ ι n (fun p _ => (dates p:ℝ)) / n := by
  rw [frequency_eq,average]
  congr 1
  induction n with
  | zero => simp [expect,run,dates]
  | succ n ih =>
    rw [sum_range_succ,ih,expect_succ]
    simp only [dates_succ,step_const hD,mul_add,sum_add_distrib,pmf_const,expect_add]

theorem ration_bound (hD : D.Stochastic) (hδ : 0 ≤ δ) (f : Pop d b → Move b) (ι : Initial d b) :
    D.frequency (ration δ f) ι ≤ δ := by
  have hs := (average_bounded hD (ration δ f) ι changed).2
  rw [← frequency_eq] at hs
  apply limsup_le_of_le hs.isCoboundedUnder_le
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [frequency_dates hD,div_le_iff₀ (by positivity),mul_comm]
  refine le_trans ?_ (expect_const hD (ration δ f) ι n (n*δ)).le
  apply expect_on hD
  intro p hp he _
  rw [← he]
  exact (Nat.cast_le.mpr (ration.prefix hδ p hp)).trans (Nat.floor_le (by positivity))

end Arm
end Competing
