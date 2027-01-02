module
public import Candidates.Passage
public import Solutions.Costs.Step
public import Solutions.Algorithms.Vector
public import Solutions.Algorithms.Single

/-! The program uses only the dimension and reciprocal transition
probabilities. The estimate is valid at every budget in the model. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset
namespace Competing
namespace Alg.PR
variable {X U : Type} [Primcodable U] {u : X → U} {d : X → ℕ}
  {A : ∀ x, RationalArm (d x)}

theorem amp (ha : PR u (fun x => (A x).code)) :
    QR u (fun x => (A x).real.amp) := by
  unfold Arm.amp
  apply ha.dim.enumFin.sumR
  intro Y W _ v r i hr hi
  apply (enumBool v).sumR
  intro Z T _ w s a hs hb
  apply ((ha.dim.sub r hr).sub s hs).enumFin.sumR
  intro B C _ l t j ht hj
  have h := (hr.sub s hs).sub t ht
  exact QR.one.div ((ha.sub (r ∘ s ∘ t) h).transition
    (hb.sub t ht) ((hi.sub s hs).sub t ht) hj).qr

theorem cells (hd : PR u d) : QR u (fun x => Competing.cells (d x)) :=
  (hd.nr.mul QR.two).mul (hd.nr.add QR.one)

theorem stepMod (ha : PR u (fun x => (A x).code)) :
    QR u (fun x => (A x).real.stepMod) :=
  (ha.dim.cells.mul (QR.two.add ha.amp)).mul (QR.two.mul (ha.dim.nr.add QR.two))

theorem stepConstant (ha : PR u (fun x => (A x).code)) :
    QR u (fun x => (A x).real.stepConstant) :=
  ((QR.one.add ha.stepMod).add (QR.four.mul ha.dim.cells)).add
    (ha.dim.cells.mul (((ha.dim.nr.add QR.one).mul
      (QR.one.add (QR.two.mul ha.amp))).add QR.two))

end Alg.PR

theorem Arm.step_estimates {d : ℕ} {D : Arm d} (hD : D.Stochastic) (hP : D.positive)
    {C : ℚ} (he : D.stepConstant = (C:ℝ)) : stepEstimates D C := by
  have hp := stepConstant_pos hP
  rw [he] at hp
  refine ⟨by exact_mod_cast hp,fun q _ x y hx hy =>
    ⟨oneCost_pinsker hD hP q hx hy,oneCost_fluid hD hP q hx,fun q' _ x' y' hx' hy' => ?_⟩,
    fun b x y hx hy => ?_⟩
  · rw [← he]
    have hh : D.stepMod ≤ D.stepConstant := by
      unfold stepConstant; linarith [cells_nonneg d,roundMod_nonneg hP]
    exact (oneCost_mod hD hP q q' hx hy hx' hy').trans
      (mul_le_mul_of_nonneg_right hh (Real.sqrt_nonneg _))
  · rw [← he]
    exact count_estimate hD hP hx hy

theorem Solution.proves_lemma3_3 : Candidate.lemma3_3 := by
  let u := fun p : Alg.Instance => p.A.code
  have hp : Alg.PR u (fun p => p.A.code) := Alg.PR.input u
  obtain ⟨f,hf,he⟩ := hp.stepConstant
  obtain ⟨c,hc⟩ := hf.qname.program
  refine ⟨c,fun d A h => ?_⟩
  let p : Alg.Instance := ⟨d,A,h⟩
  exact ⟨_,hc p,Arm.step_estimates h.1 h.pos (he p)⟩

end Competing
