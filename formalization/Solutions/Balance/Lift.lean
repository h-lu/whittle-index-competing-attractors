module
public import Solutions.Balance.Stop

/-! Relating the stopped labelled path to the bias of the count chain. The centered drift uses loss against the relaxation. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Filter Topology Real Function
open scoped Classical
namespace Competing
open Memory Colony Empirical
namespace Balance
variable {m p s t u T : ℕ} {P : Plan m p} {h : P.Admissible} {b : Budget}
  {x : Row m p b.N}
  {E : Film m p b.N → Prop} {τ : Film m p b.N → ℕ}
  {f g : Row m p b.N → ℝ} {K : ℝ}
local notation "ν" => reel h b.N T
local notation "X" => actual P b x
local notation "Z" => Film m p b.N
local notation "R" => Row m p b.N

variable {C : Construction (size m p)} {ι : Initial (size m p) b}
  {w : Bias (size m p)} {v : QVec (size m p)}
local notation "gridW" => Bias.grid b w
local notation "onW" => fun y => Bias.grid b w (cell b y)
local notation "cost" => fun y => C.wCost (cell b y)
local notation "centered" => fun y => C.wCost (cell b y) - C.avg ι

section Grid
variable {d : ℕ} {A : Construction d} {i : Initial d b} {z : Bias d}

theorem mean_range (hg : A.arm.good) (hp : A.poisson i z) : A.avg i ∈ Set.Icc 0 A.K := by
  let Q := Arm.wChain hg.1 b
  let B := Bias.grid b z
  obtain ⟨y,_⟩ := A.anchor_nonempty b
  obtain ⟨l,_,hl⟩ := exists_min_image univ B ⟨y,mem_univ _⟩
  obtain ⟨u,_,hu⟩ := exists_max_image univ B ⟨y,mem_univ _⟩
  have h1 := Q.mono (f := fun _ => B l) (g := B) (fun j => hl _ (mem_univ _)) l
  have h2 := Q.mono (f := B) (g := fun _ => B u) (fun j => hu _ (mem_univ _)) u
  rw [FinChain.const] at h1 h2
  have hv (x : Cell d b) : B x - Q.T B x = A.wCost x - A.avg i := hp.drift hg.1 x
  have hc (x : Cell d b) : A.wCost x ∈ Set.Icc 0 A.K :=
    Construction.cost hg x.valid.wip_feasible
  exact ⟨by linarith [(hc l).1,hv l],by linarith [(hc u).2,hv u]⟩

theorem centered_bound (hg : A.arm.good) (hp : A.poisson i z) (x : Cell d b) :
    |A.wCost x - A.avg i| ≤ A.K := by
  rw [← hp.drift hg.1]
  exact hp.control hg (mean_range hg hp) x
end Grid

theorem lift_step (h : P.Admissible) {D : Arm (size m p)} (hd : D.Stochastic)
    (ha : D = (P.device.arm v).real) (x : R) (B : Cell (size m p) b → ℝ) :
    (next h x (take b.K x)).E (fun y => B (cell b y)) = (Arm.wChain hd b).T B (cell b x) := by
  subst D
  rw [← realize,Chance.E_map]
  exact exact_rule h v b hd x B

theorem lift (h : P.Admissible) (ha : C.D = (P.device.arm v).real)
    (hg : C.arm.good) (hp : C.poisson ι w) :
    Drift h b (onW) (centered) := by
  intro y
  rw [lift_step h hg.1 ha]
  exact hp.drift hg.1 _

theorem stopped_loss (ha : C.D = (P.device.arm v).real)
    (hg : C.arm.good) (hp : C.poisson ι w)
    (hh : Chance.Stop E τ s) (ht : s+u ≤ T) :
    |(onW) x - (ν).E (fun z => (onW) ((X) z (endAt E τ s u z))) -
      ((∑ t ∈ range s, (ν).E (fun z => (cost) ((X) z t))) - s * C.avg ι)| ≤
      ((s+u:ℕ):ℝ) * (C.K * (ν).pr E) := by
  have hv := (lift h ha hg hp).total (x := x) hh ht (fun y => centered_bound hg hp (cell b y))
  simp only [Chance.sub,Chance.const,sum_sub_distrib,sum_const,nsmul_eq_mul,card_range] at hv
  exact hv

end Balance
end Competing
