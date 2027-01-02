module
public import Solutions.Balance.Extreme
public import Solutions.Excursion.Fixed

/-! A one-sided stopped inequality for the mean hitting time of the fixed ball. The duration has drift at most one even on the target. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Filter Topology Real Function
open scoped Classical
namespace Competing
open Memory Colony Empirical
open Balance
namespace Decrease

variable {m p s t u T : ℕ} {P : Plan m p} {h : P.Admissible} {b : Budget}
  {x : Row m p b.N}
  {E : Film m p b.N → Prop} {τ : Film m p b.N → ℕ}
  {f g : Row m p b.N → ℝ} {K : ℝ}
local notation "ν" => reel h b.N T
local notation "X" => actual P b x
local notation "Z" => Film m p b.N
local notation "R" => Row m p b.N

open Chance Candidate
variable {C : Construction (size m p)} {v : QVec (size m p)}

theorem Drift.delay (hf : Drift h b f g) (hh : Stop E τ s) (ht : s+u ≤ T)
    (hg : ∀ y, g y ≤ 1) :
    f x - (ν).E (fun z => f ((X) z (endAt E τ s u z))) ≤ ((s+u:ℕ):ℝ) := by
  rw [hf.stopped hh ht]
  refine (sum_le_sum (g := fun _ => (1:ℝ)) fun t _ => (ν).upper fun z =>
    (mul_le_of_le_one_right (ind₀ _) (hg _)).trans (ind₁ _)).trans_eq ?_
  rw [sum_const,card_range,nsmul_eq_mul,mul_one]

theorem omit_price {Ω : Type} {μ : Chance Ω} {A : Ω → Prop} {F : Ω → ℝ}
    {L d : ℝ} (hl : 0 ≤ L) (hh : ∀ z, F z ≤ L) (hf : ∀ z, A z → F z = 0)
    (hp : d ≤ μ.pr A) :
    μ.E F ≤ (1-d)*L := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (sub_le_sub le_rfl hp) hl)
  rw [mul_comm,← μ.compl,pr,← Chance.mul]
  apply μ.mono
  intro z
  by_cases hz : A z
  · simp [hz,hf _ hz]
  simpa only [yes hz,mul_one] using hh z

theorem waiting {D : Arm (size m p)} (ha : D = (P.device.arm v).real) (hg : D.Stochastic)
    {B : Cell (size m p) b → Prop} (hb : (Arm.wChain hg b).absorbing B)
    (hh : Stop E τ s) (ht : s+u ≤ T) {d L : ℝ} (hl : 0 ≤ L)
    (hu : ∀ i, (Arm.wChain hg b).duration B i ≤ L)
    (hp : d ≤ (ν).pr (fun z => B (cell b ((X) z (endAt E τ s u z))))) :
    (Arm.wChain hg b).duration B (cell b x) ≤ (1-d)*L + ((s+u:ℕ):ℝ) := by
  let W := (Arm.wChain hg b).duration B
  let total := fun y => W (cell b y)
  let dif := fun y => W (cell b y) - (Arm.wChain hg b).T W (cell b y)
  have hw : Drift h b total dif := by
    intro y
    unfold total dif
    rw [lift_step h hg ha]
  have hv := Drift.delay (x := x) hw hh ht (fun y => hb.step (cell b y))
  have he := omit_price (F := fun z => total ((X) z (endAt E τ s u z)))
    hl (fun z => hu _) (fun z hz => hb.zero hz) hp
  exact (sub_le_iff_le_add'.mp hv).trans (add_le_add he le_rfl)

theorem maximum {n : ℕ} {D : Arm n} {hd : D.Stochastic} {B : Cell n b → Prop}
    {F : ℝ → Bool → V n} {ρ e S U M x : ℝ}
    (hb : (Arm.wChain hd b).absorbing B) (hn : nearby D hd F ρ e b)
    (hs : b.decay (-e) ≤ S) (hu : U ≤ 2*S)
    (hm : ∃ i, (Arm.wChain hd b).duration B i = M)
    (hg : ∀ d i, ‖Cell.pt (b := b) i - F b.alpha d‖ ≤ ρ →
      (Arm.wChain hd b).duration B i ≤ (1-x/4)*M + U) :
    x*M ≤ 12*S := by
  obtain ⟨Y,hy,hQ,ht⟩ := hn
  obtain ⟨j,hj⟩ := hm
  have hp (i) (hi : Cell.isIn Y i) :
      (Arm.wChain hd b).duration B i ≤ (1-x/4)*M + U := by
    obtain ⟨d,hd⟩ := hy hi
    exact hg d i hd
  have hh := hQ.majorize hp (fun y _ => sub_le_iff_le_add.mp (hb.step y)) j
  rw [hj] at hh
  linarith only [hs,hu,ht j,hh]

theorem lower {Ω : Type} {μ : Chance Ω} {f : Ω → ℝ} {e M S a y c : ℝ}
    (hs : 0 ≤ S) (ha : c+2*e ≤ a)
    (hg : |y| ≤ M) (hh : ∀ z, |f z| ≤ M)
    (ht : |y - μ.E f - S*(a-c)| ≤ S*e) :
    S*e ≤ 2*M := by
  have hm := (μ.norm f).trans (μ.upper hh)
  linarith only [abs_le.mp ht,abs_le.mp hg,abs_le.mp hm,mul_le_mul_of_nonneg_left ha hs]

theorem descent {Ω : Type} {μ : Chance Ω} {E A : Ω → Prop} {x : ℝ}
    (hh : 0 < μ.pr E) (hp : 1/2*x ≤ μ.pr E) (hq : 1/2 ≤ (given hh).pr A) :
    x/4 ≤ μ.pr (fun z => E z ∧ A z) := by
  rw [given_pr,le_div_iff₀ hh] at hq
  linarith only [hp,hq]

end Decrease
end Competing
