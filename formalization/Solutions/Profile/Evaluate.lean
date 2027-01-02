module
public import Solutions.Profile.Arctan

/-! Certified rational approximations to the normalized Gaussian profile. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter Topology Finset Real
open scoped Classical
namespace Competing
namespace Alg
variable {X U : Type} [Primcodable U] {u : X → U} {f : X → ℝ} {m : X → ℕ}

theorem QR.posApprox (hf : QR u f) (hm : PR u m) :
    QR u (fun x => Alg.posApprox (f x) (m x)) := by
  have hw := hf.div hm.nr
  apply hm.enumFin.sumR
  intro Y W _ v r j hr hj
  have h := hw.sub r hr
  exact (QR.one.div (QR.one.add (((hj.nadd (.const 1)).nr.mul h).square))).mul h

theorem QR.atanApprox (hf : QR u f) (hm : PR u m) :
    QR u (fun x => Alg.atanApprox (f x) (m x)) :=
  QR.ite (QR.zero.le hf) (hf.posApprox hm) (QR.zero.minus ((QR.zero.minus hf).posApprox hm))

theorem Approx.atan (hf : Approx u f) : Approx u (fun x => arctan (f x)) := by
  obtain ⟨z,e,hz,he,h⟩ := hf
  have hn := (PR.input (pairInput (W := ℕ) u)).snd.nadd (.const 1)
  refine ⟨_,_,hz.atanApprox hn,(hz.abs.div hn.nr).add he,fun p => ?_,fun x => ?_⟩
  · exact (abs_sub_le _ (arctan (z p)) _).trans (add_le_add
      (atanApprox_bounds _ (Nat.succ_pos _)) ((atan_lip ..).trans (h.1 p)))
  have hv := (h.limit x).abs.div_atTop (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  simpa only [Function.comp_def,pairInput,add_zero] using hv.add (h.2 x)

theorem Approx.pi : Approx u (fun _ => Real.pi) := by
  refine (QR.one.approx.atan.scale QR.four).congr fun _ => ?_
  rw [arctan_one]
  ring

end Alg

namespace Gauss
open Alg
variable {d : ℕ} {C : Construction d} {X U : Type} [Primcodable U]
  {u : X → U} {f : X → ℝ}

theorem approx_angle (hf : QR u f) {a : ℝ} (ha : QR u (fun _ => a)) (hs : C.sigma.PosDef) :
    Approx u (fun x => angle a (width C.sigma) (f x)) := by
  have h0 := Approx.pi (u := u) |>.div QR.two.approx (show (0:ℝ) < 2 by norm_num)
    (fun _ => le_rfl)
  have h1 := (((QR.one.minus hf).div hf).minus ha).approx
  have ha' := (h1.div (approx_width hs) (width_pos hs) (fun _ => le_rfl)).atan
  exact Approx.ite (hf.eq QR.zero) h0 ha'

theorem approx_chance (hf : QR u f) (hs : C.sigma.PosDef) :
    Approx u (fun x => chance C.sigma (f x)) := by
  have he := exact_shift (u := u) C
  have hn : QR u (fun _ => -shift C.sigma) := (QR.zero.minus he).congr fun _ => zero_sub _
  have hv := (approx_angle hf he hs).add (approx_angle hf hn hs)
  exact QR.one.approx.minus (hv.div Approx.pi pi_pos (fun _ => le_rfl))

theorem approx_profile (hf : QR u f) (hs : C.sigma.PosDef) (h : ∀ x, f x ∈ Set.Icc (0:ℝ) 1) :
    Approx u (fun x => C.profile (f x)) := by
  have he : Approx u (fun x => C.selectProb (f x)) :=
    (approx_chance hf hs).congr fun x => (formula hs (h x)).symm
  have hl := (PR.const (u := u) C.L).nr
  apply (he.scale (hl.add QR.one)).div (QR.one.approx.add (he.scale hl)) one_pos
  exact fun x => le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _)
    MeasureTheory.measureReal_nonneg)

end Gauss
end Competing
