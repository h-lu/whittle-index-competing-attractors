module
public import Solutions.Algorithms.Log

/-! Primitive recursive rational estimates with certified rational radii.
Pointwise convergence of the radii suffices because a program can search
for a certificate at the requested precision. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter Topology
open scoped Classical
namespace Competing.Alg
variable {X Y U W : Type} [Primcodable U] [Primcodable W] {u : X → U} {v : Y → W}
  {a b : X → ℝ} {z e : X × ℕ → ℝ}

def estimates (a : X → ℝ) (z e : X × ℕ → ℝ) :=
  (∀ p, |z p - a p.1| ≤ e p) ∧
  ∀ x, Tendsto (fun n => e (x,n)) atTop (𝓝 0)

theorem estimates.limit (h : estimates a z e) (x) :
    Tendsto (fun n => z (x,n)) atTop (𝓝 (a x)) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h.2 x)
    (fun _ => dist_nonneg) (fun n => by rw [Real.dist_eq];exact h.1 (x,n))

def Approx (u : X → U) (a : X → ℝ) : Prop :=
  ∃ z e, QR (pairInput u) z ∧ QR (pairInput u) e ∧ estimates a z e

theorem QR.approx (ha : QR u a) : Approx u a :=
  ⟨_,_,ha.sub Prod.fst (PR.input (pairInput u)).fst,QR.zero,fun p => by simp,
    fun _ => tendsto_const_nhds⟩

namespace Approx

theorem sub (ha : Approx u a) (r : Y → X) (hr : PR v (fun y => u (r y))) :
    Approx v (fun y => a (r y)) := by
  obtain ⟨z,e,hz,he,hh⟩ := ha
  let w := fun p : Y × ℕ => (r p.1,p.2)
  have h := PR.input (pairInput (W := ℕ) v)
  have hw : PR (pairInput v) (fun y => pairInput u (w y)) := (hr.sub Prod.fst h.fst).pair h.snd
  exact ⟨_,_,hz.sub w hw,he.sub w hw,fun p => hh.1 (w p),fun y => hh.2 (r y)⟩

theorem congr (ha : Approx u a) (h : ∀ x, a x = b x) : Approx u b := funext h ▸ ha

theorem ite {p : X → Prop} [DecidablePred p] (hp : Test u p) (ha : Approx u a) (hb : Approx u b) :
    Approx u (fun x => if p x then a x else b x) := by
  obtain ⟨z,e,hz,he,h⟩ := ha
  obtain ⟨w,r,hw,hr,h'⟩ := hb
  have hh := hp.sub Prod.fst (PR.input (pairInput (W := ℕ) u)).fst
  refine ⟨_,_,QR.ite hh hz hw,QR.ite hh he hr,fun s => ?_,fun x => ?_⟩
  · dsimp only
    split
    · exact h.1 _
    exact h'.1 _
  by_cases hx : p x
  · simpa only [hx,ite_true] using h.2 x
  simpa only [hx,ite_false] using h'.2 x

theorem add (ha : Approx u a) (hb : Approx u b) : Approx u (fun x => a x + b x) := by
  obtain ⟨z,e,hz,he,h⟩ := ha
  obtain ⟨w,r,hw,hr,h'⟩ := hb
  refine ⟨_,_,hz.add hw,he.add hr,fun p => ?_,fun x => by simpa using (h.2 x).add (h'.2 x)⟩
  rw [add_sub_add_comm]
  exact (abs_add_le ..).trans (add_le_add (h.1 p) (h'.1 p))

theorem minus (ha : Approx u a) (hb : Approx u b) : Approx u (fun x => a x - b x) := by
  obtain ⟨z,e,hz,he,h⟩ := ha
  obtain ⟨w,r,hw,hr,h'⟩ := hb
  refine ⟨_,_,hz.minus hw,he.add hr,fun p => ?_,fun x => by simpa using (h.2 x).add (h'.2 x)⟩
  rw [sub_sub_sub_comm]
  exact (abs_sub ..).trans (add_le_add (h.1 p) (h'.1 p))

theorem scale (ha : Approx u a) (hb : QR u b) : Approx u (fun x => b x * a x) := by
  obtain ⟨z,e,hz,he,h⟩ := ha
  have h' := hb.sub Prod.fst (PR.input (pairInput (W := ℕ) u)).fst
  refine ⟨_,_,h'.mul hz,h'.abs.mul he,fun p => ?_,
    fun x => by simpa using (h.2 x).const_mul |b x|⟩
  rw [← mul_sub,abs_mul]
  exact mul_le_mul_of_nonneg_left (h.1 p) (abs_nonneg _)

theorem div (ha : Approx u a) (hb : Approx u b) {c : ℝ} (hc : 0 < c) (h : ∀ x, c ≤ b x) :
    Approx u (fun x => a x / b x) := by
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn hc
  obtain ⟨z,e,hz,he,hz'⟩ := ha
  obtain ⟨w,r,hw,hr,hw'⟩ := hb
  have hy := hz.div hw
  have hq'' := (PR.const (u := pairInput (W := ℕ) u) q).qr
  refine ⟨_,_,hy,((he.add (hy.abs.mul hr)).add
    (QR.ite (hw.eq QR.zero) hz.abs QR.zero)).div hq'',fun p => ?_,fun x => ?_⟩
  · have hpos := hc.trans_le (h p.1)
    have h1 := mul_le_mul_of_nonneg_left (hq'.le.trans (h p.1))
      (abs_nonneg (z p / w p - a p.1 / b p.1))
    apply (le_div_iff₀ hq).mpr
    refine h1.trans ?_
    rw [← abs_of_pos hpos,← abs_mul,abs_of_pos hpos,sub_mul,div_mul_cancel₀ _ hpos.ne']
    by_cases hv : w p = 0
    · simp only [hv,div_zero,zero_mul,zero_sub,abs_neg,abs_zero,ite_true]
      apply abs_le.mpr
      constructor <;> linarith [abs_le.mp (hz'.1 p),le_abs_self (z p),neg_le_abs (z p)]
    simp only [hv,ite_false,add_zero]
    rw [show z p / w p * b p.1 - a p.1 =
      (z p-a p.1) - (z p/w p)*(w p-b p.1) by field_simp;ring]
    exact (abs_sub ..).trans (add_le_add (hz'.1 p)
      (by rw [abs_mul];exact mul_le_mul_of_nonneg_left (hw'.1 p) (abs_nonneg _)))
  have hpos := hc.trans_le (h x)
  have ht := ((hz'.2 x).add (((hz'.limit x).div (hw'.limit x) hpos.ne').abs.mul
    (hw'.2 x))).div_const (q:ℝ)
  simp only [mul_zero,add_zero,zero_div] at ht
  refine ht.congr' ?_
  filter_upwards [(hw'.limit x).eventually (lt_mem_nhds hpos)] with n hn
  rw [ite_eq_right hn.ne',add_zero];rfl

end Approx
end Competing.Alg
