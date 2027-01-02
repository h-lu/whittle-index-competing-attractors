module
public import Solutions.Passage.Pack

/-! Soundness of finite rational parameter tests. A single accepted
tuple also supplies the modulus for the variational passage function. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Real Finset Filter Topology
namespace Competing

theorem log_succ_bound {x : ℝ} (h : 1 ≤ x) : log (x+1) ≤ 4 * √x := by
  have hp : 0 < x := one_pos.trans_le h
  have hl := log_le_sub_one_of_pos (sqrt_pos.mpr (show 0 < x+1 by positivity))
  rw [log_sqrt (by positivity)] at hl
  have hv : √(x+1) ≤ 2*√x := by
    apply sqrt_le_iff.mpr
    rw [mul_pow,sq_sqrt hp.le]
    exact ⟨by positivity,by linarith⟩
  linarith

theorem log_test {x C a : ℝ} (h : 1 ≤ x) (hc : 0 ≤ C) (ha : 0 ≤ a)
    (ht : (4*C)^2 ≤ a^2*x) : C * log (x+1)/x ≤ a := by
  have hp : 0 < x := one_pos.trans_le h
  have hl : 4*C ≤ a*√x := le_of_sq_le_sq
    (by rw [mul_pow a,sq_sqrt hp.le]; exact ht) (by positivity)
  apply (div_le_iff₀ hp).mpr
  refine (mul_le_mul_of_nonneg_left (log_succ_bound h) hc).trans ?_
  linarith [mul_le_mul_of_nonneg_right hl (sqrt_nonneg x),
    congrArg (a * ·) (mul_self_sqrt hp.le)]

namespace Alg.PassPack
variable {d N : ℕ} {D : Arm d} {R : Domain d} {b : Budget} {w : PassPack} {η τ δ q : ℝ}

theorem rateTest.sound (h : rateTest D τ δ N) (hP : D.positive) (hτ : 0 < τ)
    (hN : N ≤ b.N) : D.Accurate b δ τ := by
  obtain ⟨hn,hd,hm,hl⟩ := h
  have hp : 0 < (N:ℝ) := by exact_mod_cast hn
  have hb : (N:ℝ) ≤ b.N := by exact_mod_cast hN
  refine ⟨hd,le_of_sq_le_sq ?_ (by positivity),
    log_test b.one_le (by have := Arm.stepConstant_pos hP; positivity)
      (by positivity) (hl.trans (mul_le_mul_of_nonneg_left hb (sq_nonneg _)))⟩
  rw [mul_pow,sq_sqrt (by positivity)]
  exact le_trans (mul_le_mul_of_nonneg_left
    (add_le_add_right (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left (Nat.cast_nonneg d) hp hb) (by norm_num)) _) (sq_nonneg _)) hm

namespace check
variable (h : w.check D R η)
include h

theorem τpos : 0 < (w.τ:ℝ) := by exact_mod_cast h.2.2.2.1.1
theorem γpos : 0 < w.γ := div_pos h.2.2.2.1.1 (by norm_num)
theorem large (hN : w.N ≤ b.N) : (w.n:ℝ) ≤ w.γ * b.N :=
  h.2.2.2.2.2.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hN)
    (Rat.cast_nonneg.mpr h.γpos.le))

theorem accurate (hP : D.positive) (hN : w.N ≤ b.N) : D.Accurate b w.δ w.τ :=
  h.2.2.2.2.1.sound hP h.τpos hN

theorem compress (hD : D.Stochastic) (hP : D.positive) (hR : R.valid D)
    (hq : q ∈ R.set) : D.Compression q w.n w.τ η := by
  obtain ⟨g⟩ := MeshPack.sound h.1 hR hD hq
  obtain ⟨_,⟨he,hs,hb⟩,⟨hn,hl⟩,⟨hp,ht,ht',hc⟩,_⟩ := h
  have he' : 0 < (w.eps:ℝ) := by exact_mod_cast he
  refine g.compression hD hP hn (by exact_mod_cast hp) ht' (by exact_mod_cast ht)
    he'.le (le_of_sq_le_sq ?_ he'.le) hl hc hb
  rw [mul_pow,sq_sqrt (mul_nonneg (by norm_num) g.radius.le)]
  exact hs

theorem modulus (hD : D.Stochastic) (hP : D.positive) (hR : R.valid D)
    {q q' : ℝ} (hq : q ∈ R.set) (hq' : q' ∈ R.set) {x y x' y' : V d}
    (hx : simplex x) (hy : simplex y) (hx' : simplex x') (hy' : simplex y')
    (he : changeSize q q' x y x' y' ≤ w.δ) :
    |D.passage q x y - D.passage q' x' y'| ≤ η := by
  have hd : 0 < (w.δ:ℝ) := h.2.2.2.2.1.2.1
  have hm : D.stepMod * √w.δ ≤ (w.τ:ℝ)/4 := by
    apply le_of_sq_le_sq _ (by have := h.τpos; positivity)
    rw [mul_pow,sq_sqrt hd.le]
    exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (sq_nonneg _)).trans
      h.2.2.2.2.1.2.2.1
  refine abs_sub_le_iff.mpr ⟨(h.compress hD hP hR hq').change hD hP hm hx' hy' hx hy ?_,
    (h.compress hD hP hR hq).change hD hP hm hx hy hx' hy' he⟩
  simpa only [changeSize,abs_sub_comm q q',tv_symm x x',tv_symm y y'] using he

omit h in
theorem bound {e : ℚ} (h : w.check D R e) (hD : D.Stochastic) (hP : D.positive) (hR : R.valid D) :
    passageBound D R.set e w.n w.N w.γ w.δ := by
  refine ⟨h.γpos,Rat.cast_pos.mp h.2.2.2.2.1.2.1,fun q hq b hb => ?_⟩
  have hc := h.compress hD hP hR hq
  have ha := h.accurate hP hb
  exact ⟨fun hq' _ _ hx hy => hc.sandwich hD hP ha hq'
      (Rat.cast_pos.mpr h.γpos) (by simp [γ]) (h.large hb) hx hy,
    fun _ ho _ hz _ hy ht _ hx => hc.anchor hD hP ha ho hz hy ht hx⟩

end check
end Alg.PassPack
end Competing
