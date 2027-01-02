module
public import Solutions.Birth.Coefficients

/-! Physical realization of a routed table, for any reset and tilt
meeting the numerical margins. The reference offset and the sampled
reflection are exact rational identities. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset
open scoped Classical
namespace Competing.Memory.Table
open Birth
variable {m p : ℕ} {S : Table m p} {ε : ℚ} {t : Ctrl m → Tilt p}

theorem Fits.threshold (h : S.Fits) (he : Slow p ε) (t) (j) (k) :
    (S.make ε t).thresholds j k ∈ Set.Ioo (0:ℚ) 1 := by
  have hb := abs_le.mp (h.move_bound he t j.1 k)
  have hx : (S.make ε t).excess k ∈ Set.Icc (0:ℚ) (1/10) := h.extra he k
  simp only [Plan.thresholds,Plan.base]
  split_ifs <;> constructor <;> linarith [hx.1,hx.2]

theorem Fits.admissible (h : S.Fits) (he : Slow p ε) (ht : S.perturb t) :
    (S.make ε t).Admissible := by
  refine ⟨he.pos,he.survive,h.widths,h.total,h.one,h.two,h.neutral,fun i _ k => ?_,
    fun i _ a ha => ?_,fun j k => Set.Ioo_subset_Icc_self (h.threshold he t j k)⟩
  · unfold rate; linarith [h.move_bound he t i k]
  change (if S.input i then some (t i) else none) = some a at ha
  split at ha
  next hi =>
    obtain rfl := Option.some.inj ha
    exact h.tilt he ht hi
  contradiction

theorem Fits.priceslopes (h : S.Fits) (he : Slow p ε) (ht : S.perturb t) :
    (S.make ε t).device.slopes :=
  (h.admissible he ht).margins h.zero h.sign

theorem Fits.offset (h : S.Fits) (he : Slow p ε) (t) :
    (S.make ε t).device.offset (S.excess ε) = S.δ := by
  have hv (k : Age p) : (S.make ε t).device.ρ^(k.val+1) * S.excess ε k =
      if k ∈ S.samples then S.α/2 else 0 := by
    change (1-64*ε)^(k.val+1) * _ = _
    rw [excess]
    split
    · field_simp [(pow_pos he.survive (k.val+1)).ne']
    rw [mul_zero]
  simp only [Hardware.offset,hv,← sum_filter,filter_mem_eq_inter,univ_inter,
    sum_const,nsmul_eq_mul,h.count,α]
  push_cast;ring

theorem Fits.scaled (h : S.Fits) (he : Slow p ε) (ht : S.perturb t)
    {T : Tuning m p}
    (hq : ∀ q ∈ T.J.closed, 1/2 ≤ q ∧ q ≤ 1/2 + (ε:ℝ)*S.δ/20)
    (hr : T.radius ≤ ε*S.δ/2) :
    (S.make ε t).device.Scaled (S.excess ε) T := by
  refine ⟨(h.admissible he ht).balanced,h.wide,?_,?_,?_,?_⟩ <;>
    rw [h.offset he t]
  · exact h.pos
  · exact h.small
  · exact hq
  exact hr

theorem Fits.sampled (h : S.Fits) (he : Slow p ε) (t) {i : Ctrl m} (hi : ref i = false)
    {k} (hk : k ∈ S.samples) :
    (S.make ε t).thresholds (i,false) k = 1/2 + S.excess ε k ∧
    (S.make ε t).thresholds (i,true) k = 1/2 - S.excess ε k := by
  simp only [Plan.thresholds,Plan.base,make,hi,Bool.false_eq_true,↓reduceIte,Bool.not_true,
    Bool.not_false,Bool.or_false,Bool.or_true,add_zero,Plan.move,Plan.ρ,h.sample _ hi k hk,
    excess,ite_eq_left hk]
  field_simp [(pow_pos he.survive (k.val+1)).ne']
  simp
  ring

theorem Fits.reflect (h : S.Fits) (he : Slow p ε) (t) {i j : Ctrl m}
    (hi : ref i = false) (hj : ref j = false)
    {k} (hk : k ∈ S.samples) (z : Fin (bins (Function.uncurry (S.make ε t).thresholds))) :
    Birth.common (S.make ε t).thresholds (j,true) z.rev k =
      !(Birth.common (S.make ε t).thresholds (i,false) z k) := by
  refine common_complement (fun i k => Set.Ioo_subset_Icc_self (h.threshold he t i k)) _ _ _ ?_ z
  rw [(h.sampled he t hi hk).1,(h.sampled he t hj hk).2]
  ring

theorem Fits.realize (h : S.Fits) (he : Slow p ε) (ht : S.perturb t)
    (v : QVec (size m p)) (hv : StrictAnti v) :
    let A := (S.make ε t).device
    A.Legal ∧ A.Balanced (S.excess ε) ∧ A.offset (S.excess ε) = S.δ ∧
      A.line = S.line ∧ (A.arm v).good ∧ (A.arm v).real.bounded ∧
      ∀ i, (A.arm v).real.index i = v i := by
  have ha := h.admissible he ht
  exact ⟨ha.legal,ha.balanced,h.offset he t,funext fun i => funext fun k => ha.line_eq i k,
    ha.legal.realize (h.priceslopes he ht) hv⟩

end Competing.Memory.Table
