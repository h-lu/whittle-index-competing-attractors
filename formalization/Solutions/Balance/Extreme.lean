module
public import Solutions.Balance.Gates
public import Solutions.Balance.Lift

/-! Maximum comparison for either sign after adding a constant offset on one basin. All rows, including outside both basins, have a bound. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Filter Topology Real Function
open scoped Classical
namespace Competing
open Memory Colony Empirical
namespace Balance
variable {m p : ℕ} {b : Budget} {C : Construction (size m p)} {w : Bias (size m p)}
  {ι : Initial (size m p) b} {F : ℝ → Bool → V (size m p)} {e ρ v : ℝ}
  {u d : Bool}

def sign (u : Bool) : ℝ := if u then 1 else -1
def off (u d : Bool) (v : ℝ) := if d = u then v else 0

theorem off_le (u d : Bool) (hv : 0 ≤ v) : off u d v ≤ v := by unfold off;split <;> first | exact hv | exact le_rfl

def extremal {X : Type} (near : Bool → X → Prop) (g : X → ℝ) (u : Bool) (v r : ℝ) :=
  ∃ (d : Bool) (x : X), near d x ∧
    (∀ y, sign u * g y ≤ sign u * g x - off u d v + v + r) ∧
    ∀ y, near (!u) y → sign u * g y ≤ sign u * g x - off u d v

section Finite
variable {X : Type} [Fintype X] {Q : FinChain X} {S : X → Prop} {G : Bool → X → Prop}
  {g : X → ℝ} {K T : ℝ}

theorem compare (hs : Q.absorbing S) (hk : 0 ≤ K) (ht : ∀ i, Q.duration S i ≤ T)
    (hf : ∀ i, |g i - Q.T g i| ≤ K) (hg : ∀ i, S i → ∃ d, G d i)
    (u : Bool) (hv : 0 ≤ v) : extremal G g u v (K*T) := by
  let f := sign u • g
  let W := univ.filter (fun y : Bool × X => G y.1 y.2)
  let A := fun y : Bool × X => f y.2 - off u y.1 v
  obtain ⟨i,hi⟩ := hs.1
  obtain ⟨d,hd⟩ := hg i hi
  obtain ⟨⟨l,x⟩,hx,hm⟩ := exists_max_image W A ⟨(d,i),mem_filter.mpr ⟨mem_univ _,hd⟩⟩
  have hmax (j : Bool) (y : X) (hy : G j y) :
      f y - off u j v ≤ f x - off u l v := hm (j,y) (mem_filter.mpr ⟨mem_univ _,hy⟩)
  have h₁ (y) (hy : S y) : f y ≤ f x - off u l v + v := by
    obtain ⟨j,hj⟩ := hg y hy
    linarith only [hmax j y hj,off_le u j hv]
  have h₂ (y) (_ : ¬ S y) : f y ≤ K + Q.T f y := by
    rw [show f = sign u • g from rfl,map_smul,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul]
    cases u <;> simp only [sign,ite_true,ite_false,Bool.false_eq_true] <;>
      linarith [abs_le.mp (hf y)]
  refine ⟨l,x,(mem_filter.mp hx).2,fun y => (hs.majorize h₁ h₂ y).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (ht y) hk)),?_⟩
  intro y hy
  have hu := hmax _ y hy
  rw [off,ite_eq_right (by cases u <;> decide : (!u) ≠ u),sub_zero] at hu
  exact hu
end Finite

theorem lift_extreme {X Y : Type} {G : Bool → X → Prop} {g : X → ℝ}
    {r : ℝ} {f : Y → X} (hf : Surjective f) (hh : extremal G g u v r) :
    extremal (fun d y => G d (f y)) (fun y => g (f y)) u v r := by
  obtain ⟨d,x,hx,hg,hn⟩ := hh
  obtain ⟨y,rfl⟩ := hf x
  exact ⟨d,y,hx,fun z => hg _,fun z => hn _⟩

theorem full (m p : ℕ) (b : Budget) : Surjective (cell (m := m) (p := p) b) := by
  intro i
  obtain ⟨x,hx⟩ := (Colony.index m p b.N).surjective (Cell.rep i)
  refine ⟨x,Subtype.ext ?_⟩
  change counts ((Colony.index m p b.N) x) = _
  rw [hx,Cell.counts_rep]

theorem nearby.extreme {hg : C.arm.good} (ha : nearby C.D hg.1 F ρ e b)
    (hw : C.poisson ι w) (u : Bool) (hv : 0 ≤ v) :
    extremal (fun d y => ‖Empirical.point b y - F b.alpha d‖ ≤ ρ)
      (fun y => Bias.grid b w (cell b y)) u v (C.K*b.decay (-e)) := by
  obtain ⟨Y,hy,hq,ht⟩ := ha
  let G := fun (d : Bool) (y : Cell (size m p) b) => ‖Cell.pt y - F b.alpha d‖ ≤ ρ
  have hG (y) (h : Cell.isIn Y y) : ∃ d, G d y := hy h
  exact lift_extreme (full m p b) (compare hq C.K_pos.le ht
    (hw.control hg (mean_range hg hw)) hG u hv)

theorem extremal.relax {X : Type} {G : Bool → X → Prop} {g : X → ℝ} {r s : ℝ}
    (hh : extremal G g u v r) (hs : r ≤ s) :
    extremal G g u v s := by
  obtain ⟨d,x,hx,hg,hn⟩ := hh
  exact ⟨d,x,hx,fun y => (hg y).trans (add_le_add le_rfl hs),hn⟩

theorem travel {c A S ε : ℝ} (hb : A*b.decay (c/4)*(b.N:ℝ)^1 ≤ 1)
    (hA : 0 ≤ A) (hs : b.decay (-(c/2)) ≤ S) (he : (b.N:ℝ)⁻¹ ≤ ε) :
    A*b.decay (-(c/4)) ≤ S * ε := by
  rw [pow_one] at hb
  rw [← one_div] at he
  have h₁ := le_trans ((le_div_iff₀ b.N_real).mpr hb) he
  have h₂ := mul_le_mul hs h₁ (mul_nonneg hA (b.decay_pos _).le)
    ((b.decay_pos _).le.trans hs)
  rw [mul_left_comm,← b.decay_add,show -(c/2)+c/4= -(c/4) by ring] at h₂
  exact h₂

end Balance
end Competing
