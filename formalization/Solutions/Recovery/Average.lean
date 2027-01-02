module
public import Solutions.Recovery.Performance

/-! Long-run expected averages for any bounded one-date test on the
current labelled population and actual hard-budget action. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Filter Topology
open scoped Classical
namespace Competing
variable {d : ℕ} {D : Arm d} {b : Budget} {ι : Initial d b} {σ : Policy d b}

def changed (x : Pop d b) (a : Move b) : ℝ := if intervention x a then 1 else 0
theorem changed_wip (x : Pop d b) : changed x (topK Fin.val x) = 0 := by
  simp [changed,intervention,wip_counts]

namespace Arm

abbrev TestPay (d : ℕ) (b : Budget) := Pop d b → Move b → ℝ
def average (D : Arm d) (σ : Policy d b) (ι : Initial d b) (f : TestPay d b) (n : ℕ) :=
  (∑ k ∈ range n, D.expect σ ι k (fun h x => ∑ a, (σ h x a).toReal * f x a)) / n

variable {f g : TestPay d b}

theorem average_mono (hD : D.Stochastic) (σ : Policy d b) (ι : Initial d b)
    (h : ∀ p x, ∀ a ∈ (σ p x).support, f x a ≤ g x a) : D.average σ ι f ≤ D.average σ ι g :=
  fun _ => div_le_div_of_nonneg_right (sum_le_sum fun _ _ =>
    expect_mono hD σ ι _ fun p x => pmf_mono _ (h p x)) (by positivity)

theorem average_const (hD : D.Stochastic) (σ : Policy d b) (ι : Initial d b) (c : ℝ)
    {n : ℕ} (hn : 0 < n) : D.average σ ι (fun _ _ => c) n = c := by
  simp only [average,pmf_const,expect_const hD,sum_const,card_range,nsmul_eq_mul]
  field_simp

theorem average_mul (D : Arm d) (σ : Policy d b) (ι : Initial d b) (f : TestPay d b) (c : ℝ) :
    D.average σ ι (fun x a => f x a * c) = D.average σ ι f * fun _ => c := by
  funext n
  simp only [average,Pi.mul_apply,← mul_assoc,← sum_mul,expect_mul,div_mul_eq_mul_div]

theorem average_bounded (hD : D.Stochastic) (σ : Policy d b) (ι : Initial d b)
    (f : TestPay d b) :
    IsBoundedUnder (· ≤ ·) atTop (D.average σ ι f) ∧
    IsBoundedUnder (· ≥ ·) atTop (D.average σ ι f) := by
  have hh (x a) : |f x a| ≤ ‖f‖ := by
    simpa using (norm_le_pi_norm (f x) a).trans (norm_le_pi_norm f x)
  refine ⟨isBoundedUnder_of_eventually_le (a := ‖f‖) ?_,
    isBoundedUnder_of_eventually_ge (a := -‖f‖) ?_⟩
  · filter_upwards [eventually_gt_atTop 0] with n hn
    exact (average_mono hD σ ι (fun _ x a _ => (abs_le.mp (hh x a)).2) n).trans_eq
      (average_const hD σ ι _ hn)
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact (average_const hD σ ι _ hn).symm.trans_le
    (average_mono hD σ ι (fun _ x a _ => (abs_le.mp (hh x a)).1) n)

theorem average_limit_mono (hD : D.Stochastic)
    (h : ∀ p x, ∀ a ∈ (σ p x).support, f x a ≤ g x a) (ι : Initial d b) :
    limsup (D.average σ ι f) atTop ≤ limsup (D.average σ ι g) atTop :=
  limsup_le_limsup (.of_forall (average_mono hD σ ι h))
    (average_bounded hD σ ι f).2.isCoboundedUnder_le (average_bounded hD σ ι g).1

theorem frequency_eq (D : Arm d) (σ : Policy d b) (ι : Initial d b) :
    D.frequencyAverage σ ι = D.average σ ι changed := by
  funext n
  simp only [frequencyAverage,average,changed,mul_ite,mul_one,mul_zero]

theorem frequency_range (hD : D.Stochastic) (σ : Policy d b) (ι : Initial d b) :
    D.frequency σ ι ∈ Set.Icc (0:ℝ) 1 := by
  rw [frequency,frequency_eq]
  have hc (c : ℝ) : limsup (D.average σ ι (fun _ _ => c)) atTop = c :=
    (limsup_congr ((eventually_gt_atTop 0).mono (fun _ hn =>
      average_const hD σ ι c hn))).trans (limsup_const c)
  exact ⟨(hc 0).symm.trans_le (average_limit_mono hD
      (fun _ _ _ _ => by unfold changed; split <;> norm_num) _),
    (average_limit_mono hD
      (g := fun _ _ => 1) (fun _ _ _ _ => by unfold changed; split <;> norm_num) _).trans_eq (hc 1)⟩

theorem wip_frequency (hD : D.Stochastic) (ι : Initial d b) :
    D.frequency wip ι = 0 := by
  refine le_antisymm ?_ (frequency_range hD _ _).1
  rw [frequency,frequency_eq]
  have he : ∀ (h : Past d b) x, ∀ a ∈ (wip h x : PMF (Move b)).support, changed x a ≤ 0 := by
    intro h x a ha
    obtain rfl := (Set.mem_singleton_iff.mp (show a ∈ ({topK Fin.val x} : Set _) by
      simpa [wip,priority] using ha))
    exact (changed_wip _).le
  exact (average_limit_mono hD he ι).trans_eq ((limsup_congr
    ((eventually_gt_atTop 0).mono fun _ hn => average_const hD wip ι 0 hn)).trans (limsup_const 0))

theorem frequency_mul (hD : D.Stochastic) (σ : Policy d b) (ι : Initial d b)
    {c : ℝ} (hc : 0 ≤ c) :
    limsup (D.average σ ι (fun x a => changed x a * c)) atTop = D.frequency σ ι * c := by
  rw [frequency,frequency_eq,average_mul]
  have hp : ∃ᶠ n in atTop, 0 ≤ D.average σ ι changed n := by
    refine Eventually.frequently ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact (average_const hD σ ι 0 hn).symm.trans_le
      (average_mono hD σ ι (fun _ _ _ _ => by unfold changed; split <;> norm_num) n)
  have h := (average_bounded hD σ ι changed).1
  have he : (0 : ℕ → ℝ) ≤ᶠ[atTop] fun _ => c := .of_forall fun _ => hc
  have hb := (tendsto_const_nhds (x := c) (f := atTop (α := ℕ))).isBoundedUnder_le
  exact le_antisymm (by simpa only [limsup_const] using limsup_mul_le hp h he hb)
    (by simpa only [liminf_const] using le_limsup_mul hp h he hb)

end Arm
end Competing
