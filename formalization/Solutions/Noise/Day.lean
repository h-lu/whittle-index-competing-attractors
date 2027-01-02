module
public import Solutions.Noise.Fair

/-! Upper and lower one-date bounds at the Nε² scale. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Function
open scoped Classical
namespace Competing

open Memory Memory.Node Colony
open Background Real
namespace Noise
variable {m p N K t u : ℕ} {P : Plan m p}

variable (h : P.Admissible) {r v d : ℝ}

def fade (P : Plan m p) (c : ℝ) (N : ℕ) := exp (-c*((P.ε:ℝ)^2*N))
def amount (P : Plan m p) (z : Fin N → Draw m p) := coins z / Background.mass P N

theorem transform (hm : 0 < Background.mass P N) (z : Fin N → Draw m p) :
    d ≤ |amount P z - v| ↔ d*P.ε*N ≤ |coins z-v*P.ε*N| := by
  unfold amount
  conv_lhs => rhs;arg 1;rhs;rw [← mul_div_cancel_right₀ v hm.ne']
  rw [← sub_div,abs_div,abs_of_pos hm,le_div_iff₀ hm]
  unfold Background.mass;ring_nf

theorem upper (hn : 0 < N) (hd : d*P.ε ∈ Set.Icc (0:ℝ) 1) :
    (day h N).pr (fun z => d ≤ |amount P z|) ≤ 2*fade P (d^2/4) N := by
  have ht := tails (source h) (r := 0) (by rw [draw_mean h,add_zero]) (by norm_num) N hd
  have he (z : Fin N → Draw m p) := transform (v := 0) (d := d) (mass_pos h hn) z
  simp only [zero_mul,sub_zero] at ht he
  refine le_trans (le_of_eq (Chance.iff _ he)) (ht.trans_eq ?_)
  unfold fade;ring_nf

theorem lower (hn : 0 < N) (hd : d*P.ε ∈ Set.Icc (0:ℝ) 1) (hv : |v*P.ε| ≤ 1/2)
    (hl : 2*fade P (d^2/4) N ≤ 1/2) :
    1/4 * fade P (4*v^2) N ≤ (day h N).pr (fun z => |amount P z-v| < d) := by
  let D := fun _ : Fin N => shift h hv
  let μ := Chance.batch (fun i => (D i).law)
  have ht := tails (shift h hv).law (bias h hv) hv N hd
  have he : μ.pr (fun z => ¬ |amount P z-v| < d) ≤ 1/2 := by
    refine le_trans (le_of_eq (Chance.iff _ ?_)) (ht.trans (le_trans (le_of_eq ?_) hl))
    · exact fun z => not_lt.trans (transform (mass_pos h hn) z)
    unfold fade;ring_nf
  rw [Chance.compl] at he
  unfold fade
  rw [neg_mul]
  refine (Chance.Density.many D).pay ?_ ?_
  · rw [Chance.Density.tensor];linarith
  rw [Chance.Density.square]
  dsimp only [D]
  simp only [square,prod_const,card_univ,Fintype.card_fin]
  apply le_trans (pow_le_pow_left₀ (by positivity) (show 1+4*(v*P.ε)^2 ≤ exp (4*(v*P.ε)^2) from
    by rw [add_comm];exact add_one_le_exp _) N)
  rw [← exp_nat_mul];ring_nf;exact le_rfl

end Noise
end Competing
