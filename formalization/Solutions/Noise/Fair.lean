module
public import Solutions.Background.Single
public import Solutions.Chance.Tilt

/-! Changing only the reservoir coin in the actual one-label draw. -/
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

variable (h : P.Admissible) {r v : ℝ}

def weight (r : ℝ) (z : Draw m p) := if z.2 then 1+2*r else 1-2*r

theorem fair (f : Bool → ℝ) :
    (source h).E (fun e => f e.2) = (f true + f false)/2 := by
  rw [source,Chance.E_bind];simp only [Chance.E_map,Colony.fair,Chance.const]

def shift (hr : |r| ≤ 1/2) : Chance.Density (source h) where
  w := weight r
  pos z := by unfold weight;split <;> linarith [(abs_le.mp hr).1,(abs_le.mp hr).2]
  total := by erw [fair h (fun b => if b then 1+2*r else 1-2*r)];norm_num

theorem square (hr : |r| ≤ 1/2) :
    (source h).E (fun z => (shift h hr).w z ^ 2) = 1+4*r^2 := by
  erw [fair h (fun b => (if b then 1+2*r else 1-2*r)^2)];norm_num;ring

theorem bias (hr : |r| ≤ 1/2) :
    (shift h hr).law.E (fun z => bit z.2) = 1/2+r := by
  erw [Chance.Density.eval,fair h (fun b => (if b then 1+2*r else 1-2*r)*bit b)]
  norm_num [bit];ring

theorem tails (μ : Chance (Draw m p)) (hm : μ.E (fun z => bit z.2) = 1/2+r)
    (hr : |r| ≤ 1/2) (N : ℕ) (hv : v ∈ Set.Icc (0:ℝ) 1) :
    (Chance.batch fun _ : Fin N => μ).pr (fun z => v*N ≤ |coins z-r*N|) ≤
      2*exp (-(v^2/4)*N) := by
  let g := fun z : Draw m p => bit z.2 - (1/2+r)
  have hg (z) : |g z| ≤ 1 := by
    unfold g bit;split <;> rw [abs_le] <;> constructor <;>
      linarith [(abs_le.mp hr).1,(abs_le.mp hr).2]
  have hu := Chance.tails (fun _ : Fin N => μ) univ (fun _ => blank m p)
    (b := 1) (by norm_num) hv.1 hv.2 (g := fun _ => g)
    (fun _ _ z => by linarith [hg z])
    (fun _ _ => by rw [show μ.E g = _ from μ.sub (fun z => bit z.2) (fun _ => 1/2+r),hm,Chance.const,sub_self])
    (fun _ _ => μ.upper fun z => by nlinarith [sq_le_sq.mpr ((hg z).trans (le_abs_self (1:ℝ)))])
  rw [Chance.all,card_univ,Fintype.card_fin,mul_one] at hu
  refine le_trans (le_of_eq (Chance.iff _ fun z => ?_)) hu
  unfold g coins
  rw [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring_nf

end Noise
end Competing
