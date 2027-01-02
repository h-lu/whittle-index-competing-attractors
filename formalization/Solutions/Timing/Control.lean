module
public import Solutions.Timing.Reveal

/-! The single program chosen before population size fixes both gains and the sensitivity. Its entire horizon satisfies the deterministic tolerances. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Function
open scoped Classical
namespace Competing

open Filter Topology Real
namespace Timing
variable {N r k n i j t a b c : ℕ} {C D : ℝ}


open Calendar.Relay
variable {A B H μ : ℝ} {l h₀ : ℕ}
local notation "κ" => index r N
local notation "n₁" => cut r κ
local notation "j₁" => reveal r κ
local notation "l₁" => finish r κ
local notation "u₁" => deadline r κ
local notation "b₁" => horizon r κ
local notation "H₁" => half κ
local notation "γ" => ceiling N κ
local notation "Z" => spread N n₁
local notation "Y" => amp N n₁
local notation "J" => latch r
local notation "R" => clock r
local notation "E" => error N κ
local notation "D₁" => ((2*unit r:ℕ) : ℝ)

variable {I : Type} [Fintype I] {P : Calendar.Logic.Program I}

theorem grid_rate (P : Calendar.Logic.Program I) : 1 ≤ P.exponent :=
  le_trans (by decide : 1 ≤ 8) P.at_least

theorem rate (P : Calendar.Logic.Program I) : (P.table.R:ℝ) = clock P.exponent := by
  simp [Calendar.Logic.Program.table,clock]

theorem lock (P : Calendar.Logic.Program I) : (P.table.S:ℝ) = latch P.exponent := by
  simp [Calendar.Logic.Program.table,latch]

theorem sensitivity_fit (P : Calendar.Logic.Program I) :
    (2*((P.sensitivity:ℝ)+1))^8 ≤ clock P.exponent := by
  have hh : (2*(P.sensitivity:ℝ)+2)^8+100 < (P.table.R:ℝ) := by exact_mod_cast P.strict
  rw [← rate,mul_add,mul_one];linarith only [hh]

theorem numerical (hr : 8 ≤ r) (hN : 0 < N) (hk : 1 ≤ κ) (ha : 0 < A)
    (hh : (100*A*(D₁+1)^2) * (κ:ℝ)^3 * σ N ≤ 1 / 2^b₁) :
    Margin (A*E) b₁ := by
  have ht : 1 ≤ r := by omega
  have hu := (horizon_size ht hk).2
  have he := (magnitudes ht hN hk).1
  have hσ := sigma_pos hN
  have hh' : 100*((b₁:ℝ)+1)^2 * (A*E) ≤ 100*((D₁+1)*κ)^2 * (A*(κ*σ N)) := by
    have h₁ : 0 ≤ E := by unfold error;positivity
    gcongr
  rw [Margin,decay,div_pow,one_pow]
  exact hh'.trans ((le_of_eq (by ring)).trans hh)

theorem margin (hr : 8 ≤ r) (ha : 0 < A) :
    ∀ᶠ N in atTop, Margin (A*error N (index r N)) (horizon r (index r N)) := by
  have ht : 1 ≤ r := by omega
  filter_upwards [eventually_gt_atTop 0,(index_large ht).eventually (eventually_ge_atTop 1),
    beats ht le_rfl (by rw [mul_one];exact pow_le_pow_right₀ (by norm_num) hr :
      (2*(1:ℝ))^8 ≤ R) 3 (100*A*(D₁+1)^2)] with N hN hk hh
  apply numerical hr hN hk ha
  simpa using hh

theorem program (P : Calendar.Logic.Program I) (ha : 0 < A) :
    ∀ᶠ N in atTop, let k := index P.exponent N
                   AccurateThrough P.table (A*error N k) (horizon P.exponent k) := by
  let W := (P.sensitivity:ℝ)+1
  have hd : 1 ≤ W := Calendar.Relay.sensitivity P.table
  have hr := grid_rate P
  filter_upwards [eventually_gt_atTop 0,(index_large hr).eventually (eventually_ge_atTop 1),
    beats hr hd (sensitivity_fit P) 1 (16*A)] with N hN hk hh
  let k := index P.exponent N
  let b := horizon P.exponent k
  change 16*A*(k:ℝ)^1*σ N*W^b ≤ 1 / 2^b at hh
  change 2*(A*error N k)*W^b ≤ decay b / 8
  rw [decay,div_pow,one_pow]
  have hm := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (magnitudes hr hN hk).1 ha.le) (pow_nonneg (zero_le_one.trans hd) b)
  change A*error N k * W^b ≤ A*(k*σ N)*W^b at hm
  linarith only [hm,hh]

theorem error_zero (hr : 1 ≤ r) :
    Tendsto (fun N => error N (index r N)) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨a,ha⟩ := eventually_atTop.1 ((through hr 1 0 (2/ε)).and
    ((eventually_gt_atTop 0).and ((index_large hr).eventually (eventually_ge_atTop 1))))
  refine ⟨a,fun N hN => ?_⟩
  obtain ⟨ht,hn,hk⟩ := ha N hN
  simp only [zero_mul,pow_zero,mul_one,pow_one] at ht
  have hp := sigma_pos hn
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (by unfold error;positivity)]
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀ hε] at ht
  exact (magnitudes hr hn hk).1.trans_lt (by linarith)

end Timing
end Competing
