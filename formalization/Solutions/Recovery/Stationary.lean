module
public import Solutions.Recovery.Average

/-! Stationary interventions on the labelled process. All starts give
the same reward and intervention frequency under a fixed selector. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Filter Topology
open scoped Classical
namespace Competing
open Support Candidate
variable {d : ℕ} {D : Arm d} {b : Budget} {C : Construction d}
  {ι : Initial d b} {h : Bias d} {f : Pop d b → Move b}

namespace Arm

theorem labelled_positive (hD : D.Stochastic) (hp : D.positive) (f : Pop d b → Move b) :
    (D.labelledChain hD f).Positive := by
  refine ⟨1,one_pos,fun i j => ?_⟩
  rw [pow_one]
  change 0 < D.step i (f i) j
  apply Finset.prod_pos
  exact fun k _ => hp (i k) (act (f i) k) (j k)

theorem average_mix (hD : D.Stochastic) (f : Pop d b → Move b) (ι : Initial d b)
    (r : TestPay d b) :
    D.average (deterministic f) ι r =
      (labelledChain hD f).mix (fun x => (ι x).toReal) (fun x => r x (f x)) := by
  have hr : (fun h x => ∑ a, (deterministic f h x a).toReal * r x a) =
      fun _ x => r x (f x) := funext fun _ => funext fun _ => pmf_pure _ _
  funext n
  simp only [average,hr,expect,chain_power hD,FinChain.mix,FinChain.avg]
  rw [sum_comm]
  simp only [sum_div,mul_sum,mul_div_assoc]

theorem fixed_limits (hD : D.Stochastic) (hp : D.positive) (f : Pop d b → Move b) :
    ∃ p, (labelledChain hD f).Balanced p ∧ ∀ ι : Initial d b,
      Tendsto (D.cesaro (deterministic f) ι) atTop (𝓝 (∑ x, p x * D.reward x (f x))) ∧
      Tendsto (D.frequencyAverage (deterministic f) ι) atTop
        (𝓝 (∑ x, p x * changed x (f x))) := by
  let : Nonempty (Pop d b) := ⟨fun _ => ⟨0,hD.1⟩⟩
  obtain ⟨p,hp'⟩ := (labelledChain hD f).stationary
  refine ⟨p,hp',fun ι => ?_⟩
  obtain ⟨q,hq,hl⟩ := (labelledChain hD f).occupation (fun x => (ι x).toReal)
    (fun _ => ENNReal.toReal_nonneg) (pmf_total ι)
  rw [hp'.unique (labelled_positive hD hp f) hq,chain_cesaro hD,frequency_eq,average_mix hD]
  exact ⟨hl _,hl _⟩

theorem frequency_poisson (hD : D.Stochastic) (hp : D.positive) (f : Pop d b → Move b)
    (ι : Initial d b) :
    ∃ g : Pop d b → ℝ, ∀ x, D.frequency (deterministic f) ι + g x =
      changed x (f x) + ∑ y, D.step x (f x) y * g y := by
  obtain ⟨p,hs,hl⟩ := fixed_limits hD hp f
  obtain ⟨c,g,_,he⟩ := (labelled_positive hD hp f).poisson (fun x => changed x (f x))
    (fun _ => ⟨0,hD.1⟩)
  have hf : D.frequency (deterministic f) ι = c := (hl ι).2.limsup_eq.trans (hs.gain he)
  rw [hf]
  exact ⟨g,he⟩

theorem changed_positive (hD : D.Stochastic) (hp : D.positive) (f : Pop d b → Move b)
    (ι : Initial d b) {x} (hx : intervention x (f x)) :
    0 < D.frequency (deterministic f) ι := by
  obtain ⟨p,hs,hl⟩ := fixed_limits hD hp f
  rw [frequency,(hl ι).2.limsup_eq]
  exact sum_pos' (fun i _ => mul_nonneg (hs.1 _) (by unfold changed; split <;> norm_num))
    ⟨x,mem_univ _,mul_pos ((labelled_positive hD hp f).pos hs x)
      (by simp [changed,hx])⟩

end Arm

theorem ranked_counts (b : Budget) (r : State d → ℕ) (m : Counts d) (i : State d) :
    ranked r b.alpha (proportions b m) i = (byRank b r m i : ℝ) / b.N := by
  simp only [ranked,proportions,vec_apply,Budget.alpha,byRank,Nat.cast_min,
    cast_sub_posPart,Nat.cast_sum,← sum_div,← sub_div]
  rw [← min_div_div_right b.N_real.le,← max_div_div_right b.N_real.le,zero_div]

namespace Construction

def action (C : Construction d) (x : Pop d b) :=
  if C.onTrigger x then topK C.pulseRank x else topK Fin.val x

theorem triggered_eq (C : Construction d) (b : Budget) :
    (C.triggered : Policy d b) = deterministic C.action := by
  funext p x
  simp only [triggered,action,deterministic]
  split <;> rfl

theorem pulse_inj (C : Construction d) : Function.Injective C.pulseRank :=
  Fin.val_injective.comp (Equiv.swap C.D₀ C.C₁).injective

theorem action_def (C : Construction d) {x : Pop d b} (hx : C.onTrigger x) :
    activeCounts x (C.action x) = byRank b C.pulseRank (counts x) := by
  rw [action,ite_eq_left hx,topK_counts _ C.pulse_inj]

end Construction

theorem Candidate.pulse.changes (hp : pulse C) (hb : b.alpha ∈ C.J.closed)
    (x : Pop d b) : intervention x (C.action x) ↔ C.onTrigger x := by
  constructor
  · intro he
    by_contra hh
    exact he (by rw [Construction.action,ite_eq_right hh,wip_counts])
  intro hx he
  obtain ⟨_,_,_,η,_,hη,h⟩ := hp
  obtain ⟨i,hi⟩ := (h _ hb).2.2 _ hx |>.1
  rw [ranked_counts,allocation_counts,← C.action_def hx,he,sub_self,abs_zero] at hi
  exact hη.not_ge hi

theorem Candidate.pulse.dates (hp : pulse C) (hg : C.arm.good) : triggerDates C := by
  intro b hb
  obtain ⟨p,_,ht⟩ := Arm.fixed_limits hg.1 hg.pos (C.action (b := b))
  simp only [Construction.VB,Construction.dB,Construction.triggered_eq,
    Arm.upper,Arm.frequency,(ht _).1.limsup_eq,(ht _).2.limsup_eq]
  constructor
  · intro x a ha
    rw [deterministic,PMF.support_pure,Set.mem_singleton_iff] at ha
    rw [ha]
    exact hp.changes hb x
  intro ι
  exact ⟨(ht ι).1,(ht ι).2,fun _ => by simp⟩

end Competing
