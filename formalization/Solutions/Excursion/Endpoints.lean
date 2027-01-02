module
public import Solutions.Excursion.Corrected

/-! The endpoint and span conclusions in the frozen comparison with
the actual worst hitting time. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter Topology Finset Real
open scoped Classical
namespace Competing
open Candidate
variable {d : ℕ} {C : Construction d} {ε : ℝ} {b : Budget}

theorem Bias.span_approx {h : Bias d} {f : Cell d b → ℝ} {T c e : ℝ}
    (hc : 0 ≤ c) (hf : ∀ i, f i ∈ Set.Icc 0 T)
    (hz : ∃ i, f i = 0) (hm : ∃ i, f i = T)
    (ha : ∀ i, |grid b h i - c*f i| ≤ e) : |span b h - c*T| ≤ 2*e := by
  obtain ⟨x,hx⟩ := hz
  obtain ⟨y,hy⟩ := hm
  have hn : (biasValues b h).Nonempty := ⟨_,_,x.valid,rfl⟩
  have hl : -e ≤ sInf (biasValues b h) := by
    refine le_csInf hn ?_
    rintro _ ⟨m,hm,rfl⟩
    let z : Cell d b := ⟨m,mem_countSet.mpr hm⟩
    change -e ≤ grid b h z
    linarith [abs_le.mp (ha z),mul_nonneg hc (hf z).1]
  have hu : sSup (biasValues b h) ≤ c*T+e := by
    refine csSup_le hn ?_
    rintro _ ⟨m,hm,rfl⟩
    let z : Cell d b := ⟨m,mem_countSet.mpr hm⟩
    change grid b h z ≤ _
    linarith [abs_le.mp (ha z),mul_le_mul_of_nonneg_left (hf z).2 hc]
  have hx' : sInf (biasValues b h) ≤ grid b h x := (biasValues.bounds x.valid h).1
  have hy' : grid b h y ≤ sSup (biasValues b h) := (biasValues.bounds y.valid h).2
  have h1 := ha x
  have h2 := ha y
  rw [hx,mul_zero] at h1
  rw [hy] at h2
  unfold span
  exact abs_le.mpr (by constructor <;> linarith [abs_le.mp h1,abs_le.mp h2])

namespace Candidate.regions
variable (hr : regions C) (ht : transfer C) (hp : prices C) (hpulse : pulse C)
  (ha : C.allEntrances)
include hr ht hp hpulse ha

theorem span_relative (he : 0 < ε) :
    ∀ᶠ b in budgets C.J.closed, ∀ (ι : Initial d b) h, C.poisson ι h →
      relative ε (span b h) (C.scale b ι) := by
  have hv := half_pos (sub_pos.mpr ht.1.cycle)
  filter_upwards [hr.duration ht,ht.coefficients,
    hr.corrected ht hp hpulse ha (half_pos (mul_pos he hv))] with b hm hc hb
  obtain ⟨hs,_,hu,hh⟩ := hm
  obtain ⟨x,hx⟩ := hs.1
  intro ι h hz
  have hh' := (hc ι).2.1
  have hT := (hs.nonneg x).trans (hu x)
  have hh'' := Bias.span_approx (f := C.wait ht.1.1.1) (hv.le.trans hh')
    (fun i => ⟨hs.nonneg i,hu i⟩) ⟨x,hs.zero hx⟩ hh (hb ι h hz)
  change |span b h - C.coeff ι*C.T₀ b| ≤ ε*(C.coeff ι*C.T₀ b)
  exact hh''.trans (by linarith [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hh' hT) he.le])

theorem costly_bias (he : 0 < ε) :
    ∀ᶠ b in budgets C.J.closed, ∀ (ι : Initial d b) h, C.poisson ι h →
      ∀ i : Cell d b, C.costly i → |Bias.grid b h i - C.scale b ι| ≤ ε*C.T₀ b := by
  filter_upwards [hr.corrected ht hp hpulse ha (half_pos he),ht.coefficients,
    hr.near_worst ht hpulse ha (div_pos (half_pos he) C.K_pos)] with b hb hc hw
  intro ι h hh i hi
  have hn := (half_pos (sub_pos.mpr ht.1.cycle)).le.trans (hc ι).2.1
  have ht' := mul_le_mul_of_nonneg_left (show |C.wait ht.1.1.1 i - C.T₀ b| ≤
    ε/2/C.K*C.T₀ b from hw i hi) C.K_pos.le
  rw [← mul_assoc,mul_div_cancel₀ _ C.K_pos.ne'] at ht'
  have h1 := (mul_le_mul_of_nonneg_right (hc ι).2.2 (abs_nonneg _)).trans ht'
  rw [← abs_of_nonneg hn,← abs_mul,mul_sub] at h1
  exact (abs_sub_le _ (C.coeff ι * C.wait ht.1.1.1 i) _).trans
    ((add_le_add (hb ι h hh i) h1).trans (by linarith))

theorem endpoints : biasEnds C := by
  intro ε he
  apply uniformLarge_iff.mpr
  filter_upwards [hr.grid,hr.span_relative ht hp hpulse ha he,hr.fixed_small ht he,
    hr.near_worst ht hpulse ha he,hr.costly_bias ht hp hpulse ha he]
      with b hv hs hf hm hc
  obtain ⟨x,hx⟩ := hv.2
  refine ⟨⟨_,x.valid,hx⟩,fun ι h hh => ⟨hs ι h hh,fun m hm' => ?_⟩⟩
  let i : Cell d b := ⟨m,mem_countSet.mpr hm'⟩
  constructor
  · intro hi
    have ht' := hf ι h hh i hi
    change |Bias.grid b h i| ≤ _
    rw [abs_of_nonneg ht'.1];exact ht'.2
  intro hi
  refine ⟨?_,hc ι h hh i hi⟩
  change relative ε (C.D.meanHit b C.A₀ i.val) (C.T₀ b)
  rw [Arm.mean_eq ht.1.1.1]
  exact hm i hi

end Candidate.regions
end Competing
