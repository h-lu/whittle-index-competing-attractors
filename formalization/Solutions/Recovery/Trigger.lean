module
public import Solutions.Recovery.Lines

/-! An exponentially accurate pulse and a near-maximal change in bias
determine the pulse frequency relative to the exact hard-optimality gap. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter Topology Real
namespace Competing
variable {d : ℕ} {C : Construction d} {ε e : ℝ}

theorem frequency_sandwich {G R S a : ℝ} (he : e ∈ Set.Ioc (0:ℝ) (1/2)) (hε : 2*e ≤ ε)
    (hG : 0 < G) (hS : 0 < S) (hl : (1-e)*G ≤ R) (hu : R ≤ G)
    (ha : R ≤ a * ((1+e)*S)) (hb : a * ((1-e)*S) ≤ R) :
    relative ε a (G/S) := by
  have h1 : (1-2*e)*G ≤ a*S := by
    apply le_of_mul_le_mul_right _ (by linarith [he.1] : 0 < 1+e)
    linarith [mul_nonneg (sq_nonneg e) hG.le]
  have h2 : a*S ≤ (1+2*e)*G := by
    apply le_of_mul_le_mul_right _ (by linarith [he.2] : 0 < 1-e)
    have hh := mul_nonneg (show 0 ≤ (1-2*e)*e from mul_nonneg (by linarith [he.2]) he.1.le) hG.le
    linarith
  unfold relative
  rw [← mul_le_mul_iff_left₀ hS,← abs_of_pos hS,← abs_mul,abs_of_pos hS,sub_mul,
    div_mul_cancel₀ _ hS.ne',mul_assoc,div_mul_cancel₀ _ hS.ne']
  exact abs_le.mpr (by constructor <;> linarith [mul_le_mul_of_nonneg_right hε hG.le])

namespace Candidate

def fastTrigger (C : Construction d) :=
  ∃ c : ℝ, 0 < c ∧ uniformLarge C.J.closed fun b =>
    ∀ ι, C.Vstar - C.VB b ι ≤ exp (-c*b.N)

theorem fastTrigger.gain (hb : fastTrigger C) (ht : transfer C) (he : 0 < e) :
    ∀ᶠ b in budgets C.J.closed, ∀ ι,
      (1-e)*C.D.gap b ι ≤ C.VB b ι - C.D.wValue b ι ∧
      C.VB b ι - C.D.wValue b ι ≤ C.D.gap b ι := by
  obtain ⟨a,ha,hg⟩ := ht.2.2.2.2
  obtain ⟨c,hc,hh⟩ := hb
  filter_upwards [hg.eventually,hh.eventually,budgets.quota C.J.closed,
    (budgets.grow C.J.closed).eventually (log_floor_exp ha (half_pos hc)),
    (budgets.decay C.J.closed (half_pos hc)).eventually (gt_mem_nhds he)]
      with b h1 h2 hq h3 h4
  intro ι
  have hu : C.D.hard b ι ≤ C.Vstar :=
    (Arm.hard_le_relaxed ht.1.1.1 b ι).trans_eq (ht.flat _ hq)
  have hh' : b.decay (c/2) ≤ C.D.gap b ι := by
    simpa only [Budget.decay,neg_mul,mul_comm (c/2)] using h3.trans (h1 ι).1
  have hl : exp (-c*b.N) ≤ e * C.D.gap b ι :=
    (show exp (-c*b.N) = b.decay (c/2) * b.decay (c/2) by
      rw [← Budget.decay_add,add_halves,Budget.decay,neg_mul,neg_mul,mul_comm c]).trans_le
        (mul_le_mul h4.le hh' (b.decay_pos _).le he.le)
  unfold Arm.gap at *
  exact ⟨by linarith [h2 ι],sub_le_sub (Arm.upper_le_hard ht.1.1.1 _ _) le_rfl⟩

theorem fastTrigger.frequency (hb : fastTrigger C) (ht : transfer C) (hp : prices C)
    (hpulse : pulse C) (hr : returnGrowth C) (hs : biasEnds C) (hd : dropOnTrigger C) :
    triggerLaw C := by
  refine ⟨hb,fun ε hε => uniformLarge_iff.mpr ?_⟩
  let e := min (1/2) (ε/2)
  have he : 0 < e := lt_min (by norm_num) (half_pos hε)
  have h1 : e ≤ 1/2 := min_le_left ..
  obtain ⟨_,_,hu⟩ := ht.uniform_gap
  have ⟨_,_,_,_,hg⟩ := hr
  filter_upwards [hu.eventually,hg.eventually,hb.gain ht he,
    ht.line_upper hr hs he,hpulse.line_lower hd he] with b hu hg hv hl hw
  intro ι
  obtain ⟨h,hh,_⟩ := Construction.poisson_exists ht.1.1 hp ι
  have hS := hg.2.2.2 ι
  have hG := (hu ι).2.2.1
  exact frequency_sandwich ⟨he,h1⟩ (by unfold e; linarith [min_le_right (1/2:ℝ) (ε/2)])
    hG hS (hv ι).1 (hv ι).2
    (hh.gain_upper ht.1.1 hp (mul_nonneg (by linarith) hS.le) (hl ι h hh) _)
    (hh.gain_lower ht.1.1 hp (mul_nonneg (by linarith) hS.le) _ (hw ι h hh))

end Candidate
end Competing
