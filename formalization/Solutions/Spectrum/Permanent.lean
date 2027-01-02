module
public import Solutions.Spectrum.Realization

/-! Uniform permanent reordering guarantee with the same exponent
as the comparison against the hard optimum. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter Topology Real
namespace Competing

theorem log_floor_exp {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, exp (-c*n) ≤ (log n)^(-a) := by
  have ht := isLittleO_log_id_atTop.bound (div_pos hc ha)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually ht,
    eventually_gt_atTop 1] with n hn hp
  have h1 : (1:ℝ) < n := by exact_mod_cast hp
  have hl := log_pos h1
  rw [rpow_def_of_pos hl,exp_le_exp]
  rw [id,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hl,abs_of_pos (zero_lt_one.trans h1)] at hn
  have h := (mul_le_mul_of_nonneg_right ((log_le_self hl.le).trans hn) ha.le)
  rw [mul_right_comm,div_mul_cancel₀ _ ha.ne'] at h
  linarith

theorem uniformLarge.shrink {S T : Set ℝ} {p : Budget → Prop} (h : uniformLarge S p)
    (hs : T ⊆ S) : uniformLarge T p := by
  obtain ⟨M,hM⟩ := h
  exact ⟨M,fun b hb hx => hM b hb (hs hx)⟩

theorem uniformLarge.inter {S : Set ℝ} {p q : Budget → Prop} (h : uniformLarge S p)
    (g : uniformLarge S q) : uniformLarge S fun b => p b ∧ q b := by
  obtain ⟨M,hM⟩ := h
  obtain ⟨N,hN⟩ := g
  exact ⟨max M N,fun b hb hx =>
    ⟨hM b ((max_le_iff.mp hb).1) hx,hN b ((max_le_iff.mp hb).2) hx⟩⟩

theorem uniformLarge.along {S : Set ℝ} {p : Budget → Prop} {B : Sizes} {q : ℝ}
    (h : uniformLarge S p) (hb : along B q) (hs : ∀ᶠ n in atTop, (B n).alpha ∈ S) :
    ∀ᶠ n in atTop, p (B n) := by
  obtain ⟨L,hL⟩ := h
  exact ((hb.1.eventually (eventually_ge_atTop L)).and hs).mono
    fun n hh => hL _ hh.1 hh.2

namespace Candidate
variable {d : ℕ} {C : Construction d}

theorem transfer.flat (h : transfer C) (q : ℝ) (hq : q ∈ C.J.closed) :
    C.D.relaxed q = C.Vstar := (h.2.1.1 q hq).2.1

theorem transfer.permanent (h : transfer C) (hl : localStructure C) :
    permanentRecovery C := by
  have hs : C.I.closed ⊆ C.J.closed := hl.2.1.trans C.J.inside_closed
  have hv : C.D.relaxed C.I.left = C.Vstar :=
    h.flat _ (hs ⟨le_rfl,by exact_mod_cast hl.1.2.1.le⟩)
  obtain ⟨a,ha,hb⟩ := h.2.2.2.2
  obtain ⟨c,hc⟩ := h.2.2.1
  obtain ⟨hadj,hc,M,hm,hn⟩ := hc
  refine ⟨fun q hq => (h.flat q (hs hq)).trans hv.symm,⟨a,ha,hb.shrink hs⟩,c,
    ⟨hadj,hc,M,hm,by rw [hv];exact hn.shrink hs⟩,?_⟩
  obtain ⟨R,hR⟩ := (hb.inter hn).shrink hs
  obtain ⟨L,hL⟩ := eventually_atTop.1 (log_floor_exp ha (half_pos hc))
  refine ⟨max R L,fun b hN hq ι => ?_⟩
  obtain ⟨hr,hl⟩ := max_le_iff.mp hN
  obtain ⟨hg,hu⟩ := hR b hr hq
  obtain ⟨h1,h2,h3⟩ := hu ι
  have he := (hL _ hl).trans (hg ι).1
  rw [show -(c/2)*b.N = -c*b.N/2 by ring] at he
  have hp := (exp_pos _).trans_le he
  have ht : C.D.hard b ι - C.permanent b ι ≤ exp (-c*b.N) :=
    by linarith [(exp_pos (-M*b.N))]
  dsimp only
  rw [one_sub_div hp.ne',Arm.gap,sub_sub_sub_cancel_right]
  refine ⟨hp,div_nonneg (by linarith) hp.le,(div_le_iff₀ hp).mpr (ht.trans ?_)⟩
  exact (show exp (-c*b.N) = exp (-c*b.N/2)*exp (-c*b.N/2) by
    rw [← exp_add];congr 1;ring).le.trans (mul_le_mul_of_nonneg_left he (exp_pos _).le)

end Candidate
end Competing
