module
public import Solutions.Barrier.TimeLog

/-! Only a fixed accuracy of the relative recovery estimate is used.
The logarithmic floor on the *actual gap* bounds the error made when
replacing the intervention frequency with 1 / T₀ on the logarithmic scale. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter Topology Real
namespace Competing
variable {d : ℕ} {C : Construction d} {b : Budget} {ι : Initial d b}

theorem relative.half {x y : ℝ} (h : relative (1/2) x y) :
    y/2 ≤ x ∧ x ≤ 3*y/2 := by
  obtain ⟨hl,hu⟩ := abs_le.mp h
  constructor <;> linarith

theorem relative.product {x t k g : ℝ} (ht : 0 < t) (hk : 0 < k)
    (hg : 0 < g) (h : relative (1/2) x (g/(k*t))) :
    0 < x ∧ (1/(2*k))*g ≤ x*t ∧ x*t ≤ 3/(2*k)*g := by
  obtain ⟨l,u⟩ := h.half
  refine ⟨lt_of_lt_of_le (by positivity) l,?_,?_⟩
  · convert mul_le_mul_of_nonneg_right l ht.le using 1
    field_simp
  · convert mul_le_mul_of_nonneg_right u ht.le using 1
    field_simp

theorem product_log {v G a x k K : ℝ} (ha : 0 < a) (hx : 1 < x)
    (hk : 0 < k) (hK : 0 < K) (hl : (log x)^(-a) ≤ G)
    (hu : G ≤ 1) (hv : k*G ≤ v) (hw : v ≤ K*G) :
    |log v| ≤ |log k| + |log K| + a * log (x+1) := by
  have hp := log_pos hx
  have ht := mul_pos hk (rpow_pos_of_pos hp (-a))
  have h1 := log_le_log ht ((mul_le_mul_of_nonneg_left hl hk.le).trans hv)
  rw [log_mul hk.ne' (rpow_pos_of_pos hp _).ne',log_rpow hp] at h1
  have h2 := log_le_log (ht.trans_le ((mul_le_mul_of_nonneg_left hl hk.le).trans hv))
    (hw.trans (mul_le_of_le_one_right hK.le hu))
  have h3 := mul_le_mul_of_nonneg_left ((log_le_self hp.le).trans (log_le_log
    (zero_lt_one.trans hx) (le_add_of_nonneg_right zero_le_one))) ha.le
  refine abs_le.mpr ⟨?_,?_⟩
  · linarith [neg_le_abs (log k),abs_nonneg (log K)]
  · linarith [le_abs_self (log K),abs_nonneg (log k),
      mul_nonneg ha.le (log_nonneg (by linarith : 1 ≤ x+1))]

namespace Candidate

theorem transfer.uniform_gap (h : transfer C) :
    ∃ a : ℝ, 0 < a ∧ uniformLarge C.J.closed fun b =>
      ∀ ι, 1 < (b.N:ℝ) ∧ (log b.N)^(-a) ≤ C.D.gap b ι ∧
        0 < C.D.gap b ι ∧ C.D.gap b ι ≤ 1 ∧
        (C.cycleCost-1)/2 ≤ C.cycleCost - (C.Vstar - C.D.wValue b ι) ∧
        C.cycleCost - (C.Vstar - C.D.wValue b ι) ≤ C.cycleCost := by
  obtain ⟨a,ha,hb⟩ := h.2.2.2.2
  obtain ⟨c,_,hc,M,_,hm⟩ := h.2.2.1
  have hp := half_pos (sub_pos.mpr h.1.cycle)
  have ht : Tendsto (fun n : ℕ => exp (-c*n)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,neg_mul] using
      tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hc)
  obtain ⟨L,hL⟩ := eventually_atTop.1 (ht.eventually (gt_mem_nhds hp))
  obtain ⟨R,hR⟩ := hb.inter hm
  refine ⟨a,ha,max R L,fun b hn hq ι => ?_⟩
  obtain ⟨hr,hl⟩ := max_le_iff.mp hn
  obtain ⟨hg,hh⟩ := hR b hr hq
  have hn' : 1 < (b.N:ℝ) := by exact_mod_cast (show 1 < b.N from
    lt_of_le_of_lt b.pos b.lt)
  have hw := rpow_pos_of_pos (log_pos hn') (-a)
  obtain ⟨h1,h2⟩ := hg ι
  have he : 0 < C.D.gap b ι := hw.trans_le h1
  refine ⟨hn',h1,he,h2.trans (sub_le_self _ hw.le),?_⟩
  obtain ⟨h3,h4,h5⟩ := hh ι
  rw [Arm.gap] at h2 he
  constructor <;> linarith [hL _ hl,exp_pos (-M*b.N)]

theorem transfer.log_product (h : transfer C) (hb : triggerLaw C) :
    ∃ m : ℕ, uniformLarge C.J.closed fun b => 0 < C.T₀ b →
      ∀ ι, 0 < C.dB b ι ∧ |log (C.dB b ι * C.T₀ b)| ≤ m * log (b.N+1) := by
  obtain ⟨a,ha,hu⟩ := h.uniform_gap
  have hp := half_pos (sub_pos.mpr h.1.cycle)
  have hc := zero_lt_one.trans h.1.cycle
  let k := 1/(2*C.cycleCost)
  let K := 3/(2*((C.cycleCost-1)/2))
  have hk : 0 < k := by unfold k; positivity
  have hK : 0 < K := div_pos (by norm_num) (mul_pos two_pos hp)
  let l := |log k| + |log K|
  obtain ⟨m,hm⟩ := exists_nat_gt (l / log 2 + a)
  obtain ⟨N,hN⟩ := hu.inter (hb.2 (1/2) (by norm_num))
  refine ⟨m,N,fun b hn hq hT ι => ?_⟩
  obtain ⟨hg,ht⟩ := hN b hn hq
  obtain ⟨h1,h2,h3,h4,h5,h6⟩ := hg ι
  obtain ⟨h7,h8,h9⟩ := relative.product hT (hp.trans_le h5) h3 (ht ι)
  have hlow := mul_le_mul_of_nonneg_right
    (one_div_le_one_div_of_le (mul_pos two_pos (hp.trans_le h5))
      (mul_le_mul_of_nonneg_left h6 two_pos.le)) h3.le
  have hupp := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left
    (by norm_num : (0:ℝ) ≤ 3) (mul_pos two_pos hp)
    (mul_le_mul_of_nonneg_left h5 two_pos.le)) h3.le
  refine ⟨h7,(product_log ha h1 hk hK h2 h4 (hlow.trans h8) (h9.trans hupp)).trans ?_⟩
  have h2' := log_pos (show (1:ℝ) < 2 by norm_num)
  have ht := (div_lt_iff₀ h2').mp (lt_sub_iff_add_lt.mpr hm)
  have h0 := (div_nonneg (show 0 ≤ l by unfold l; positivity) h2'.le).trans
    (lt_sub_iff_add_lt.mpr hm).le
  have ha' := log_le_log (by norm_num : (0:ℝ) < 2) (show (2:ℝ) ≤ b.N+1 by linarith)
  change l + _ ≤ _
  linarith [mul_le_mul_of_nonneg_left ha' h0]

end Candidate
end Competing
