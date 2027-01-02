module
public import Solutions.Passage.Accuracy

/-! Logarithmic hitting-probability bounds by two path constructions.
Rounding an efficient path gives the lower bound. Extracting a decreasing
potential from the recursion and shortening it gives the converse. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Real
namespace Competing.Arm
variable {d n : ℕ} {D : Arm d} {b : Budget} {q γ τ η δ a : ℝ} {x y : V d}

theorem Route.hit (h : D.Route q x y n a) (hD : D.Stochastic) (hP : D.positive)
    (hc : D.Accurate b δ τ) (hq : |b.alpha-q| < δ)
    {m l : Cell d b} (hm : tv x (Cell.pt m) ≤ d/(b.N:ℝ)) (hl : tv y (Cell.pt l) ≤ d/(b.N:ℝ)) :
    exp (-(b.N:ℝ)*(a+n*(τ/2))) ≤ (wChain hD b).hit l n m := by
  have step {x y : V d} (hx : simplex x) (hy : simplex y) {m l : Cell d b}
      (hm : tv x (Cell.pt m) ≤ d/(b.N:ℝ)) (hl : tv y (Cell.pt l) ≤ d/(b.N:ℝ)) :
      exp (-(b.N:ℝ)*(D.oneCost q x y + τ/2)) ≤ (wChain hD b).P m l := by
    apply (le_log_iff_exp_le (wChain_pos hD hP m l)).mp
    have ht := (abs_le.mp (hc.kernel hD hP hq hx hy hm hl)).2
    have hh := (div_le_iff₀ b.N_real).mp (sub_le_iff_le_add.mp ht)
    linarith
  induction h generalizing m with
  | one hx hy he =>
    rw [FinChain.hit_one,Nat.cast_one,one_mul]
    exact (exp_le_exp.mpr (by nlinarith [b.N_real])).trans (step hx hy hm hl)
  | @cons x y z n a v hx ht he ih =>
    obtain ⟨u,hu⟩ := ht.start.roundCell b
    refine le_trans ?_ ((wChain hD b).hit_step l n m u)
    refine le_trans ?_ (mul_le_mul (step hx ht.start hm hu) (ih hu hl) (exp_pos _).le
      (wChain hD b |>.nonneg _ _))
    rw [← exp_add,exp_le_exp,Nat.cast_succ]
    linarith [mul_le_mul_of_nonneg_left he b.N_real.le]

def negLog (b : Budget) (p : ℝ) := -(Real.log p) / b.N

theorem negLog_one (b : Budget) : negLog b 1 = 0 := by simp [negLog]
theorem negLog_nonneg {p : ℝ} (hp : 0 < p) (hl : p ≤ 1) : 0 ≤ negLog b p :=
  div_nonneg (neg_nonneg.mpr (log_nonpos hp.le hl)) b.N_real.le

theorem negLog_anti {p t : ℝ} (hp : 0 < p) (hl : p ≤ t) :
    negLog b t ≤ negLog b p :=
  div_le_div_of_nonneg_right (neg_le_neg (log_le_log hp hl)) b.N_real.le

theorem negLog_step {v w P : ℝ} (hv : 0 < v) (hw : 0 < w) (hp : 0 < P)
    (h : v ≤ exp (b.N*(τ/2)) * P * w) :
    negLog b P + negLog b w ≤ negLog b v + τ/2 := by
  have he := log_le_log hv h
  rw [log_mul (mul_pos (exp_pos _) hp).ne' hw.ne',log_mul (exp_pos _).ne' hp.ne',log_exp] at he
  unfold negLog
  rw [← add_div,← sub_le_iff_le_add',← sub_div,div_le_iff₀ b.N_real]
  linarith

theorem score_path (hD : D.Stochastic) (hP : D.positive) (hc : D.Accurate b δ τ)
    (hq : |b.alpha-q| < δ) (hg : γ ≤ τ/4) (x y : Cell d b)
    {t : ℕ} (ht : t ≤ horizon b γ) (hp : 0 < (wChain hD b).score y t x) :
    D.Descent q τ (fun _ => True) (Cell.pt x) (Cell.pt y)
      (negLog b ((wChain hD b).score y t x)) := by
  let Q := wChain hD b
  induction t generalizing x with
  | zero => simp [FinChain.score,FinChain.hit] at hp
  | succ t ih =>
    obtain ⟨z,hs,hz⟩ := Q.select y t x hp
    let v := if z = y then 1 else Q.score y t z
    have hv : 0 < v := hp.trans hs
    have he := hc.factor hP hg ht
    rw [Nat.cast_succ] at he
    have hn : Q.score y (t+1) x ≤ exp (b.N*(τ/2)) * Q.P x z * v :=
      hz.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right he (Q.nonneg ..)) hv.le)
    have hl := negLog_step hp hv (wChain_pos hD hP x z) hn
    have hh : |negLog b (Q.P x z) - D.oneCost q (Cell.pt x) (Cell.pt z)| ≤ τ/2 :=
      hc.kernel hD hP hq x.simplex z.simplex
        (m := x) (l := z) (by rw [tv_self]; positivity) (by rw [tv_self]; positivity)
    have hu : D.oneCost q (Cell.pt x) (Cell.pt z) + negLog b v ≤
        negLog b (Q.score y (t+1) x) + τ := by
      change negLog b (Q.P x z) + negLog b v ≤ negLog b (Q.score y (t+1) x) + τ/2 at hl
      linarith [(abs_le.mp hh).1]
    by_cases hzy : z = y
    · rw [show v = 1 by simp [v,hzy],negLog_one,add_zero,hzy] at hu
      exact .one x.simplex y.simplex trivial (negLog_nonneg hp (Q.score_le ..)) hu
    · have hv' : v = Q.score y t z := ite_eq_right hzy
      rw [hv'] at hu hv
      exact .cons x.simplex trivial (ih z (by omega) hv)
        (negLog_anti hp (hs.le.trans_eq hv')) hu

end Competing.Arm

namespace Competing.Arm
open Real
variable {d n : ℕ} {D : Arm d} {b : Budget} {q γ τ η δ : ℝ} {x y : Counts d}

theorem Compression.sandwich (h : D.Compression q n τ η) (hD : D.Stochastic) (hP : D.positive)
    (hc : D.Accurate b δ τ) (hq : |b.alpha-q| < δ) (hg₀ : 0 < γ) (hg : γ ≤ τ/4)
    (hN : n ≤ γ*b.N) (hx : ValidCounts b x) (hy : ValidCounts b y) :
    let a := D.passage q (proportions b x) (proportions b y)
    exp (-(b.N:ℝ)*(a+η)) ≤ D.byTime b y n x ∧
    D.byTime b y n x ≤ D.byTime b y (horizon b γ) x ∧
    D.byTime b y (horizon b γ) x ≤ exp (-(b.N:ℝ)*(a-η)) := by
  let m : Cell d b := ⟨x,mem_countSet.mpr hx⟩
  let l : Cell d b := ⟨y,mem_countSet.mpr hy⟩
  let Q := wChain hD b
  let a := D.passage q (Cell.pt m) (Cell.pt l)
  let H := horizon b γ
  have hh (i : ℕ) : D.byTime b y i x = Q.hit l i m := byTime_hit hD m l i
  have hlow : exp (-(b.N:ℝ)*(a+η)) ≤ Q.hit l n m := by
    obtain ⟨k,hk,hr⟩ := h.near _ _ m.simplex l.simplex
    refine le_trans ?_ (Q.hit_mono l hk m)
    apply le_trans _ (hr.hit hD hP hc hq (m := m) (l := l)
      (by rw [tv_self]; positivity) (by rw [tv_self]; positivity))
    apply exp_le_exp.mpr
    refine mul_le_mul_of_nonpos_left ?_ (neg_nonpos.mpr b.N_real.le)
    change a + η/2 + _ ≤ _
    linarith [h.budget' hk,h.small,h.pos]
  have hmid := Q.hit_mono l (le_horizon hN) m
  have hp : 0 < Q.hit l H m := (exp_pos _).trans_le (hlow.trans hmid)
  have hp' : 0 < Q.score l H m := div_pos hp (by positivity)
  have ht : a ≤ negLog b (Q.score l H m) + η/2 :=
    h.lower _ _ _ (score_path hD hP hc hq hg m l le_rfl hp')
  dsimp only
  rw [hh,hh]
  refine ⟨hlow,hmid,?_⟩
  have he := (log_le_iff_le_exp (by positivity : 0 < (H:ℝ)+1)).mpr (hc.extra hP hg₀ hg)
  rw [negLog,FinChain.score,log_div hp.ne' (by positivity)] at ht
  have hu := (le_div_iff₀ b.N_real).mp (sub_le_iff_le_add.mpr ht)
  apply (log_le_iff_le_exp hp).mp
  change Real.log (Q.hit l H m) ≤ -(b.N:ℝ)*(a-η)
  linarith [mul_le_mul_of_nonneg_left (by linarith [h.small,h.pos] : τ ≤ η) b.N_real.le]

theorem Compression.anchor (h : D.Compression q n τ η) (hD : D.Stochastic) (hP : D.positive)
    (hc : D.Accurate b δ τ) {E : Orbit d} (ho : D.orbit q E) {z : V d} (hz : z ∈ E)
    (hy : ValidCounts b y) (ht : tv (proportions b y) z ≤ d/(b.N:ℝ))
    {x : V d} (hx : simplex x) :
    |D.passage q x (proportions b y) - D.between q {x} E| ≤ η := by
  rw [ho.to_eq hD hP hx hz]
  have hp := hc.pos
  apply (passage_change hD hP q hx hy.simplex hx (ho.simplex hD hz) _ _ hc.mod).trans
  · linarith [h.small,h.pos]
  · rw [tv_self]; positivity
  · exact ht.trans (by linarith [tv_nonneg (proportions b y) z])

end Competing.Arm
