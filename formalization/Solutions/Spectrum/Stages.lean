module
public import Solutions.Reduction.Quotas

/-! Exact stage windows. Taking one step on a fixed arithmetic grid just
after the left endpoint still stays below the next endpoint eventually. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter Topology Real
namespace Competing

def edge (s : ℕ) := 2^(2^(s^2))

theorem edge_gt (s : ℕ) : s^2 < edge s :=
  Nat.lt_two_pow_self.trans Nat.lt_two_pow_self

theorem edge_double (s : ℕ) : 2*edge s ≤ edge (s+1) := by
  unfold edge
  rw [mul_comm,← pow_succ]
  exact Nat.pow_le_pow_right (by decide)
    (Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.pow_lt_pow_left (Nat.lt_succ_self s) (by decide)))

theorem logb_edge (s : ℕ) : logb 2 (logb 2 (edge s)) = (s:ℝ)^2 := by
  unfold edge
  push_cast
  have h : logb 2 2 = 1 := by simp
  rw [logb_pow,h,mul_one]
  push_cast
  rw [logb_pow,h,mul_one]
  push_cast
  rfl

theorem stage_window {s N : ℕ} (hl : edge s ≤ N) (hu : N < edge (s+1)) :
    stage N = s := by
  have h2 : (1:ℝ) < 2 := by norm_num
  have he : (1:ℝ) < edge s := by
    exact_mod_cast (one_lt_pow₀ (by decide : 1 < (2:ℕ)) (by positivity : 2^(s^2) ≠ (0:ℕ)))
  have hn : (1:ℝ) < N := he.trans_le (by exact_mod_cast hl)
  have hlo := logb_le_logb_of_le h2 (logb_pos h2 he)
    (logb_le_logb_of_le h2 (zero_lt_one.trans he) (by exact_mod_cast hl : (edge s:ℝ) ≤ N))
  have hhi := logb_lt_logb h2 (logb_pos h2 hn)
    (logb_lt_logb h2 (zero_lt_one.trans hn) (by exact_mod_cast hu : (N:ℝ) < edge (s+1)))
  rw [logb_edge] at hlo hhi
  rw [Nat.cast_add,Nat.cast_one] at hhi
  exact (Nat.floor_eq_iff (sqrt_nonneg _)).mpr
    ⟨(le_sqrt (by positivity) ((sq_nonneg _).trans hlo)).mpr hlo,
      (sqrt_lt' (by positivity)).mpr hhi⟩

theorem stage_limit : Tendsto stage atTop atTop :=
  let h := Real.tendsto_logb_atTop (by norm_num : (1:ℝ) < 2)
  tendsto_nat_floor_atTop.comp (tendsto_sqrt_atTop.comp
    (h.comp (h.comp tendsto_natCast_atTop_atTop)))

def throughStages (B : Sizes) : Prop :=
  Tendsto (fun n => stage (B n).N) atTop atTop ∧
    ∀ᶠ s in atTop, ∃ n ≥ s, stage (B n).N = s

theorem full.through {B : Sizes} (hb : full B) : throughStages B := by
  refine ⟨stage_limit.comp (show Tendsto (fun n => (B n).N) atTop atTop from
      tendsto_id.congr' (hb.mono fun _ h => h.symm)),?_⟩
  obtain ⟨k,hk⟩ := eventually_atTop.1 hb
  filter_upwards [eventually_ge_atTop k] with s hs
  have he := edge_gt s
  have h : s ≤ edge s := by nlinarith
  refine ⟨edge s,h,?_⟩
  rw [hk _ (hs.trans h)]
  exact stage_window le_rfl ((show edge s < 2*edge s by omega).trans_le (edge_double s))

theorem multiples_through {q : ℚ} (hq : q ∈ Set.Ioo (0:ℚ) 1) :
    throughStages (multiples q) := by
  refine ⟨stage_limit.comp (along_multiples hq).1,?_⟩
  filter_upwards [eventually_ge_atTop q.den] with s hs
  have hp := q.den_pos
  have he := edge_gt s
  have h1 : s*q.den ≤ edge s := by nlinarith
  have h2 : q.den < edge s := by nlinarith
  refine ⟨edge s / q.den,(Nat.le_div_iff_mul_le hp).mpr h1,?_⟩
  rw [(multiples_exact hq _).1,Nat.succ_mul,mul_comm (edge s/q.den)]
  have := Nat.div_add_mod (edge s) q.den
  have := Nat.mod_lt (edge s) hp
  exact stage_window (by omega) ((show _ < 2*edge s by omega).trans_le (edge_double s))

theorem throughStages.acc_eq {B : Sizes} (hb : throughStages B) (u : ℕ → ℝ) :
    acc (fun n => u (stage (B n).N)) = acc u := by
  ext x
  rw [mem_acc_iff,mem_acc_iff,mapClusterPt_iff_frequently,mapClusterPt_iff_frequently]
  refine ⟨fun h s hs => hb.1.frequently (h s hs),fun h s hs => ?_⟩
  apply frequently_atTop.2
  intro k
  obtain ⟨j,hu,hj,n,hn,he⟩ :=
    ((h s hs).and_eventually ((eventually_ge_atTop k).and hb.2)).exists
  exact ⟨n,hj.trans hn,by rw [he];exact hu⟩

end Competing
