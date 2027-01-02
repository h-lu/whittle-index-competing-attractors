module
public import Solutions.Spectrum.Stages
public import Solutions.Timed.Frequency
public import Solutions.Scale.Upper

/-! Integer clocks for the comparison. A coarser grid tied to the two power-of-two gains only changes the onset by a fixed number of periods. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Function
open scoped Classical
namespace Competing

open Filter Topology Real
namespace Timing
variable {N r k n i j t a b c : ℕ} {C D : ℝ}

def unit (r : ℕ) := 8*r*(r+1)
def index (r N : ℕ) := Nat.log 2 N / (2*unit r)
def onset (r k : ℕ) := 8*r*k
def horizon (r k : ℕ) := onset r k + 8*k
def half (k : ℕ) := k.sqrt
def root (k : ℕ) := k.sqrt.sqrt
def cut (r k : ℕ) := onset r k - half k
def σ (N : ℕ) := (√N)⁻¹
def error (N k : ℕ) := σ N * root k
def amp (N n : ℕ) := σ N * (n*√n)

theorem log_large : Tendsto (Nat.log 2) atTop atTop :=
  tendsto_atTop.2 fun i => (eventually_ge_atTop (2^i)).mono fun _ =>
    Nat.le_log_of_pow_le (by decide)

theorem sqrt_large : Tendsto Nat.sqrt atTop atTop :=
  tendsto_atTop.2 fun i => (eventually_ge_atTop (i*i)).mono fun _ => Nat.le_sqrt.mpr

theorem half_large : Tendsto half atTop atTop := sqrt_large
theorem root_large : Tendsto root atTop atTop := sqrt_large.comp sqrt_large
theorem unit_pos (hr : 0 < r) : 0 < unit r := by unfold unit;positivity
theorem index_large (hr : 0 < r) : Tendsto (index r) atTop atTop := by
  refine tendsto_atTop.2 fun i => ?_
  filter_upwards [log_large.eventually (eventually_ge_atTop (i*(2*unit r)))] with N hN
  exact (Nat.le_div_iff_mul_le (Nat.mul_pos (by decide) (unit_pos hr))).mpr hN

theorem log_bounds (hr : 0 < r) (N : ℕ) :
    index r N * (2*unit r) ≤ Nat.log 2 N ∧
      Nat.log 2 N < (index r N+1)*(2*unit r) :=
  ⟨Nat.div_mul_le_self ..,(Nat.div_lt_iff_lt_mul (Nat.mul_pos (by decide) (unit_pos hr))).mp
    (Nat.lt_succ_self _)⟩

theorem compare (hr : 0 < r) (hN : 0 < N) :
    (2:ℝ)^(unit r*index r N) ≤ √N ∧ √N < (2:ℝ)^(unit r*(index r N+1)) := by
  obtain ⟨hl,hu⟩ := log_bounds hr N
  have hlo : 2 ^ (unit r*index r N*2) ≤ N :=
    (Nat.pow_le_pow_right (by decide) (by nlinarith)).trans (Nat.pow_log_le_self 2 hN.ne')
  have hhi : N < 2 ^ (unit r*(index r N+1)*2) :=
    (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _).trans_le
      (Nat.pow_le_pow_right (by decide) (by nlinarith))
  rw [pow_mul] at hlo hhi
  exact ⟨(le_sqrt (by positivity) (by positivity)).mpr (by exact_mod_cast hlo),
    (sqrt_lt' (by positivity)).mpr (by exact_mod_cast hhi)⟩

theorem sigma_pos (hN : 0 < N) : 0 < σ N := by unfold σ;positivity

theorem calibrate (hr : 0 < r) (hN : 0 < N) :
    (2:ℝ)^(-(unit r : ℤ)) < σ N * 2^(unit r*index r N) ∧
      σ N * 2^(unit r*index r N) ≤ 1 := by
  obtain ⟨hl,hu⟩ := compare hr hN
  rw [σ,zpow_neg,zpow_natCast,inv_mul_eq_div]
  constructor
  · rw [lt_div_iff₀' (by positivity),← div_eq_mul_inv,div_lt_iff₀ (by positivity)]
    rw [mul_add,mul_one,pow_add] at hu;exact hu
  exact (div_le_one (by positivity)).mpr hl

theorem stage_index (hN : 2 ≤ N) : stage N = (Nat.log 2 (Nat.log 2 N)).sqrt := by
  let s := (Nat.log 2 (Nat.log 2 N)).sqrt
  have hp : 0 < Nat.log 2 N := Nat.le_log_of_pow_le (by decide) (by simpa)
  apply stage_window
  · exact (Nat.pow_le_pow_right (by decide : 0 < 2)
      ((Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.sqrt_le' _)).trans
        (Nat.pow_log_le_self 2 hp.ne'))).trans (Nat.pow_log_le_self 2 (by omega))
  exact (Nat.log_lt_iff_lt_pow (by decide) (by omega : N ≠ 0)).mp
    ((Nat.log_lt_iff_lt_pow (by decide) hp.ne').mp (Nat.lt_succ_sqrt' _))

open Calendar.Machine
theorem stage_range (hN : 2 ≤ N) :
    repetitions (stage N) ≤ Nat.log 2 N ∧ Nat.log 2 N < repetitions (stage N+1) := by
  have hp : 0 < Nat.log 2 N := Nat.le_log_of_pow_le (by decide) (by simpa)
  rw [stage_index hN]
  exact ⟨(Nat.pow_le_pow_right (by decide) (Nat.sqrt_le' _)).trans (Nat.pow_log_le_self 2 hp.ne'),
    (Nat.log_lt_iff_lt_pow (by decide) hp.ne').mp (Nat.lt_succ_sqrt' _)⟩

theorem sizes (hr : 1 ≤ r) (hk : 1 ≤ k) :
    k ≤ cut r k ∧ cut r k ≤ onset r k ∧ onset r k ≤ horizon r k ∧
      horizon r k ≤ k * (2*unit r) := by
  have hm : half k ≤ k := Nat.sqrt_le_self _
  have ht : 8*k ≤ onset r k := by unfold onset;nlinarith
  unfold cut horizon
  refine ⟨by omega,by omega,by omega,?_⟩
  rw [onset,← add_mul,mul_comm k]
  exact Nat.mul_le_mul_right _ (by unfold unit;nlinarith)

theorem program_window (hr : 1 ≤ r) (hN : 2 ≤ N) (hk : 1 ≤ index r N)
    (ht : index r N ≤ t) (hu : t ≤ horizon r (index r N)) :
    Timed.ScaleWindow (4*unit r) (stage N) t := by
  obtain ⟨hl,hg⟩ := log_bounds hr N
  obtain ⟨ha,hb⟩ := stage_range hN
  constructor
  · exact (ha.trans hg.le).trans (by nlinarith [Nat.mul_le_mul_right (unit r) (show index r N+1 ≤ 2*t by omega)])
  exact hu.trans (((sizes hr hk).2.2.2.trans hl).trans (hb.le.trans
    (Nat.le_mul_of_pos_left _ (Nat.mul_pos (by decide) (unit_pos hr)))))

theorem stage_power (hr : 1 ≤ r) (a : ℕ) :
    ∀ᶠ N in atTop, (stage N+3)^a ≤ index r N := by
  filter_upwards [eventually_ge_atTop 2,stage_limit.eventually (poly_le_exp (a+1)),
    stage_limit.eventually (eventually_ge_atTop (2^a * (4*unit r))),
    (index_large hr).eventually (eventually_ge_atTop 1)] with N hN h hp hk
  have hl := (program_window hr hN hk le_rfl
    ((sizes hr hk).1.trans ((sizes hr hk).2.1.trans (sizes hr hk).2.2.1)))
  apply hl.absorb
  have he : stage N ≤ stage N ^ 2 := by nlinarith
  refine le_trans ?_ (h.trans (Nat.pow_le_pow_right (by decide) he))
  rw [pow_succ]
  calc
    _ ≤ ((stage N+2)*2)^a * (4*unit r) := by gcongr;omega
    _ ≤ _ := by rw [mul_pow,mul_assoc];gcongr;omega

end Timing
end Competing
