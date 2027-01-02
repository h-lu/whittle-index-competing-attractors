module
public import Solutions.Rates.Flux
public import Solutions.Passage.Sandwich

/-! Convert the finite-time cut inequality to an additive comparison
on the negative logarithmic scale. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Real
open scoped Classical
namespace Competing

def Budget.decay (b : Budget) (v : ℝ) := exp (-(b.N:ℝ)*v)
variable {b : Budget}

theorem Budget.decay_anti (b : Budget) : StrictAnti b.decay :=
  fun _ _ h => exp_lt_exp.mpr (mul_lt_mul_of_neg_left h (neg_neg_of_pos b.N_real))

theorem Budget.decrease {x y : ℝ} (h : b.decay x ≤ b.decay y) : y ≤ x :=
  le_of_not_gt (fun hz => (b.decay_anti hz).not_ge h)

theorem Budget.decay_pos (b : Budget) (v) : 0 < b.decay v := exp_pos _
theorem Budget.decay_add (b : Budget) (x y) :
    b.decay (x+y) = b.decay x * b.decay y := by rw [decay,mul_add,exp_add]; rfl

theorem Budget.decay_zero (b : Budget) : b.decay 0 = 1 := by simp [decay]
theorem Budget.decay_neg (b : Budget) (x) : b.decay (-x) = exp (x*b.N) := by
  rw [decay,neg_mul_neg,mul_comm]

theorem Arm.decay_log {p : ℝ} (hp : 0 < p) (b : Budget) : b.decay (negLog b p) = p := by
  rw [Budget.decay,negLog,neg_div,neg_mul_neg,mul_div_cancel₀ _ b.N_real.ne',exp_log hp]

namespace FinChain
variable {X : Type*} [Fintype X] [DecidableEq X]

structure Scale (Q : FinChain X) (μ : X → ℝ) (b : Budget) (c : X → X → ℝ)
    (M e : ℝ) (S : X → Prop) (n t : ℕ) : Prop where
  stationary : Q.Balanced μ
  pos : ∀ i, 0 < μ i
  small : 0 < e ∧ e ≤ 1
  card : (Fintype.card X:ℝ) + 1 ≤ b.decay (-e)
  length : (n:ℝ) ≤ b.decay (-e)
  cap : ∀ i j, c i j ≤ M
  lower : ∀ i j, b.decay (c i j + e) ≤ Q.hit j n i
  upper : ∀ i j, Q.hit j (t+1) i ≤ b.decay (c i j - e)
  tail : ∀ i, Q.avoid S t i ≤ b.decay (2*M+10)

namespace Scale
variable {Q : FinChain X} {μ : X → ℝ} {c : X → X → ℝ} {M e : ℝ} {S : X → Prop} {n t : ℕ}
  (h : Q.Scale μ b c M e S n t)
include h

theorem small_weight (x : X) : ∃ y, Arm.negLog b (μ y) ≤ e := by
  obtain ⟨y,_,hy⟩ := exists_max_image univ μ ⟨x,mem_univ _⟩
  refine ⟨y,Budget.decrease (b := b) ?_⟩
  rw [Arm.decay_log (h.pos _)]
  have ht := sum_le_sum hy
  rw [sum_const,card_univ,nsmul_eq_mul,h.stationary.2.1] at ht
  have hv : 1 ≤ b.decay (-e)*μ y := ht.trans
    (mul_le_mul_of_nonneg_right (by linarith [h.card]) (h.pos _).le)
  apply le_of_mul_le_mul_left _ (b.decay_pos (-e))
  rwa [← Budget.decay_add,neg_add_cancel,Budget.decay_zero]

theorem transfer (x y : X) :
    Arm.negLog b (μ y) ≤ Arm.negLog b (μ x) + c x y + 2*e := by
  have h1 := mul_le_mul_of_nonneg_left (h.lower x y) (h.pos x).le
  have h2 := (h1.trans (h.stationary.hit_le x y n)).trans
    (mul_le_mul_of_nonneg_right h.length (h.pos y).le)
  have h3 : b.decay (Arm.negLog b (μ x) + (c x y + e)) ≤ b.decay (-e + Arm.negLog b (μ y)) := by
    rw [Budget.decay_add,Budget.decay_add b (-e),Arm.decay_log (h.pos x),Arm.decay_log (h.pos y)]
    exact h2
  linarith [Budget.decrease h3]

theorem weight_cap (x : X) : Arm.negLog b (μ x) ≤ M + 3*e := by
  obtain ⟨y,hy⟩ := h.small_weight x
  linarith [h.transfer y x,h.cap y x]

theorem reverse {x y : X} (B : X → Prop) (hx : B x) (hy : S y) (hy' : ¬B y) :
    ∃ i j, S i ∧ ¬ B i ∧ B j ∧
      Arm.negLog b (μ i) + c i j ≤ Arm.negLog b (μ x) + c x y + 6*e := by
  by_contra! hf
  let v := Arm.negLog b (μ x) + c x y
  let P := b.decay (v+5*e)
  have hp : 0 < P := b.decay_pos _
  have ht (i) : Q.avoid S t i ≤ P :=
    (h.tail i).trans (b.decay_anti.antitone (by unfold v; linarith [h.weight_cap x,h.cap x y,h.small.2]))
  have hu (i) (hs : S i) (hi : ¬B i) (j) (hj : B j) : μ i * Q.hit j (t+1) i ≤ P := by
    refine (mul_le_mul_of_nonneg_left (h.upper i j) (h.pos i).le).trans ?_
    have hh := hf i j hs hi hj
    rw [← Arm.decay_log (h.pos i) b,← Budget.decay_add]
    exact b.decay_anti.antitone (by unfold v; linarith)
  have hg := h.stationary.cut hx hy hy' hp.le hp.le ht hu n
  have hc : (Fintype.card X : ℝ)^2 + 1 ≤ b.decay (-e)*b.decay (-e) := by
    rw [← sq]
    exact le_trans (by nlinarith [Nat.cast_nonneg (α := ℝ) (Fintype.card X)])
      (pow_le_pow_left₀ (by positivity) h.card 2)
  have hl : b.decay (v+e) ≤ μ x * Q.hit y n x := by
    unfold v
    rw [add_assoc,Budget.decay_add,Arm.decay_log (h.pos x)]
    exact mul_le_mul_of_nonneg_left (h.lower x y) (h.pos x).le
  have hh : b.decay (v+e) ≤ b.decay (-e) * ((b.decay (-e)*b.decay (-e))*P) := by
    refine (hl.trans hg).trans (mul_le_mul h.length ?_ (by positivity) (b.decay_pos _).le)
    simpa only [add_mul,one_mul] using mul_le_mul_of_nonneg_right hc hp.le
  unfold P at hh
  rw [← Budget.decay_add,← Budget.decay_add,← Budget.decay_add] at hh
  linarith [Budget.decrease hh,h.small.1]

end Scale
end FinChain
end Competing
