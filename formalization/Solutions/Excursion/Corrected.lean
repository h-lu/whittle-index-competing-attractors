module
public import Solutions.Excursion.Maximum

/-! On the whole grid the bias equals the cost differential times the
mean wait, up to an error small compared with the worst mean. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter Topology Finset Real
open scoped Classical
namespace Competing
open Candidate
variable {d : ℕ} {C : Construction d} {ε : ℝ}

theorem budgets.cancel_error (S : Set ℝ) {v u K : ℝ} (hv : 0 < v) (hu : v ≤ u)
    (hk : 0 ≤ K) (he : 0 < ε) :
    ∀ᶠ b in budgets S, K * b.decay (-(v/2)) * b.decay u < ε := by
  have hh := (decay S (half_pos hv)).const_mul K
  rw [mul_zero] at hh
  filter_upwards [hh.eventually (gt_mem_nhds he)] with b hb
  rw [mul_assoc,← b.decay_add]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (b.decay_anti.antitone
    (show v/2 ≤ -(v/2)+u by linarith)) hk) hb

theorem Candidate.regions.corrected (hr : regions C) (ht : transfer C) (hp : prices C)
    (hpulse : pulse C) (ha : C.allEntrances) (he : 0 < ε) :
    ∀ᶠ b in budgets C.J.closed, ∀ (ι : Initial d b) h, C.poisson ι h →
      ∀ x : Cell d b, |Bias.grid b h x - C.coeff ι * C.wait ht.1.1.1 x| ≤ ε*C.T₀ b := by
  let a := ε/3
  have ha' : 0 < a := by unfold a;positivity
  obtain ⟨k,hk,hd⟩ := hr.drift ht hp (show 0 < a/4 by positivity)
  obtain ⟨u,hu,hs⟩ := hr.stopping ht hk
  obtain ⟨w,_,hw,_,hg⟩ := hr.growth ht
  let v := min w u
  have hv : 0 < v := lt_min hw hu
  filter_upwards [hd,hs,hg.eventually,hr.duration ht,hr.fixed_small ht ha',
    ha.durations ht hr hpulse (half_pos hv),budgets.subexp C.J.closed hv ha' C.K,
    budgets.cancel_error C.J.closed hv (min_le_right w u) C.K_pos.le
      (show 0 < a/4 by positivity),budgets.quota C.J.closed]
    with b hblock hstop hT hm hf hgate hsmall hcancel hq
  have hl := hT.2.1
  rw [← b.decay_neg] at hl
  have hsmall' := hsmall _ ((b.decay_anti.antitone
    (neg_le_neg (min_le_left w u))).trans hl)
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast (hr.time hq).trans_le hk
  have hcancel' : C.K*b.decay (-(v/2))*b.decay u < k*a/4 :=
    hcancel.trans_le (by linarith [le_mul_of_one_le_left ha'.le hk'])
  intro ι h hh x
  let g := C.corrected ht.1.1.1 ι h
  have h0 (i : Cell d b) (hi : C.base i) : |g i| ≤ a*C.T₀ b := by
    have he : C.wait ht.1.1.1 i = 0 := hm.1.zero hi
    simp only [g,Construction.corrected,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,he,
      mul_zero,sub_zero,abs_of_nonneg (hf ι h hh i hi).1]
    exact (hf ι h hh i hi).2
  have h1 (i : Cell d b) : |g i - (C.stop ht.1.1.1 b).T g i| ≤ C.K := by
    change |(g - (C.stop ht.1.1.1 b).T g) i| ≤ C.K
    rw [show g - (C.stop ht.1.1.1 b).T g = C.localCost from hh.correct _ hm.1]
    exact Construction.localCost_bound ht i
  have hx := hm.1.excursion (A := C.costly) (k := k) hgate.1 (fun _ => Or.inl)
    (fun _ hi => Or.imp id (fun h => hpulse.inside hq h) hi) hgate.2 C.K_pos.le
    (b.decay_pos _).le ha' hcancel' h0 h1 (fun i hi =>
      ⟨(hstop i hi).1,(hstop i hi).2,hblock ι h hh i hi⟩) x
  change |g x| ≤ ε*C.T₀ b
  change |g x| ≤ _ + a*C.wait ht.1.1.1 x at hx
  have h2 := mul_le_mul_of_nonneg_left (hm.2.2.1 x) ha'.le
  unfold a at *
  linarith

end Competing
