module
public import Solutions.Barrier.Bounds
public import Solutions.Corollary3_8
public import Candidates.Bias

/-! Exact finite-size Poisson equation, including the normalization on
small grids which miss the prescribed ball. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset
open scoped Classical
namespace Competing
open Support Candidate
variable {d : ℕ} {D : Arm d} {b : Budget} {C : Construction d}
  {ι : Initial d b} {h g : Bias d}

theorem Arm.countCost_eq (D : Arm d) (b : Budget) (x a : Counts d) :
    D.countCost b x a = ∑ i, ∑ u, fraction b (x,a) i u * D.slack 0 i u := by
  simp only [countCost,fraction,div_mul_eq_mul_div,sum_div]

def Bias.grid (b : Budget) (h : Bias d) (x : Cell d b) := h x.val

theorem Arm.pushBias_step (D : Arm d) (h : Bias d) (x : Pop d b) (a : Move b) :
    D.pushBias h (counts x) (activeCounts x a) = ∑ y, D.step x a y * h (counts y) :=
  (D.step_draw_test x a h).symm

theorem Arm.wChain_apply (hD : D.Stochastic) (h : Bias d) (x : Cell d b) :
    (wChain hD b).T (Bias.grid b h) x = D.pushBias h x.val (wCounts b x.val) := by
  rw [pushBias,← count_test D x.valid.wip_feasible h,← sum_coe_sort]
  rfl

theorem Arm.wChain_positive (hD : D.Stochastic) (hp : D.positive) (b : Budget) :
    (wChain hD b).Positive :=
  ⟨1,one_pos,fun x y => by rw [pow_one]; exact wChain_pos hD hp x y⟩

namespace Construction

def anchor (C : Construction d) (x : Cell d b) :=
  Cell.pt x ∈ C.A₀ ∨ ¬ ∃ y : Cell d b, Cell.pt y ∈ C.A₀

theorem anchor_nonempty (C : Construction d) (b : Budget) :
    ∃ x : Cell d b, C.anchor x := by
  by_cases he : ∃ y : Cell d b, Cell.pt y ∈ C.A₀
  · obtain ⟨y,hy⟩ := he
    exact ⟨y,Or.inl hy⟩
  exact ⟨cellOf (fun _ => C.D₀),Or.inr he⟩

theorem poisson_iff :
    C.poisson ι h ↔
      (∀ x, ¬ValidCounts b x → h x = 0) ∧
      (∀ x : Cell d b, C.advantage ι h x.val (wCounts b x.val) = 0) ∧
      ∃ x : Cell d b, C.anchor x ∧ h x.val = 0 ∧ ∀ y : Cell d b, C.anchor y → 0 ≤ h y.val := by
  let S := {v | ∃ x, ValidCounts b x ∧ proportions b x ∈ C.A₀ ∧ h x = v}
  have hs : S.Nonempty ↔ ∃ x : Cell d b, Cell.pt x ∈ C.A₀ := by
    constructor
    · rintro ⟨_,x,hx,hm,_⟩
      exact ⟨⟨x,mem_countSet.mpr hx⟩,hm⟩
    rintro ⟨x,hx⟩
    exact ⟨_,_,x.valid,hx,rfl⟩
  constructor
  · rintro ⟨hz,ha,h1,h2⟩
    refine ⟨hz,fun x => ha _ x.valid,?_⟩
    by_cases he : S.Nonempty
    · obtain ⟨⟨x,hx,hm,hh⟩,ht⟩ := h1 he
      exact ⟨⟨x,mem_countSet.mpr hx⟩,Or.inl hm,hh,fun y hy =>
        ht ⟨_,y.valid,hy.resolve_right (not_not.mpr (hs.mp he)),rfl⟩⟩
    obtain ⟨⟨x,hx,hh⟩,ht⟩ := h2 he
    exact ⟨⟨x,mem_countSet.mpr hx⟩,Or.inr (mt hs.mpr he),hh,fun y _ => ht ⟨_,y.valid,rfl⟩⟩
  rintro ⟨hz,ha,x,hx,hh,hb⟩
  refine ⟨hz,fun y hy => ha ⟨y,mem_countSet.mpr hy⟩,fun he => ⟨⟨_,x.valid,
    hx.resolve_right (not_not.mpr (hs.mp he)),hh⟩,?_⟩,fun he => ⟨⟨_,x.valid,hh⟩,?_⟩⟩
  · rintro _ ⟨y,hy,hv,rfl⟩
    exact hb ⟨y,mem_countSet.mpr hy⟩ (Or.inl hv)
  rintro _ ⟨y,hy,rfl⟩
  exact hb ⟨y,mem_countSet.mpr hy⟩ (Or.inr (mt hs.mpr he))

theorem poisson.eq (hp : C.poisson ι h) (hD : C.D.Stochastic) (x : Cell d b) :
    C.Vstar - C.D.wValue b ι + h x.val =
      C.D.countCost b x.val (wCounts b x.val) + (Arm.wChain hD b).T (Bias.grid b h) x := by
  have ht := hp.2.1 _ x.valid
  unfold advantage at ht
  rw [Arm.wChain_apply]
  linarith

theorem poisson.unique (hp : C.poisson ι h) (hg : C.poisson ι g) (ha : C.arm.good) : h = g := by
  obtain ⟨x,hx,hz,hl⟩ := (poisson_iff.mp hp).2.2
  obtain ⟨y,hy,hw,hu⟩ := (poisson_iff.mp hg).2.2
  have he : (Arm.wChain ha.1 b).T (Bias.grid b h - Bias.grid b g) =
      Bias.grid b h - Bias.grid b g := by
    rw [map_sub]
    funext i
    rw [Pi.sub_apply,Pi.sub_apply]
    change _ = h i.val - g i.val
    linarith [hp.eq ha.1 i,hg.eq ha.1 i]
  have hc (i : Cell d b) : h i.val - g i.val = h x.val - g x.val :=
    congrFun ((Arm.wChain_positive ha.1 ha.pos b).constant he x) i
  funext m
  by_cases hm : ValidCounts b m
  · have ht : h m - g m = h x.val - g x.val := hc ⟨m,mem_countSet.mpr hm⟩
    linarith [hc y,hl y hy,hu x hx]
  exact (hp.1 m hm).trans (hg.1 m hm).symm

theorem poisson_exists (ha : C.arm.good) (hp : prices C) (ι : Initial d b) :
    ∃! h, C.poisson ι h := by
  let Q := Arm.wChain ha.1 b
  let r := fun x : Cell d b => C.D.residualAt b.alpha 0 (Cell.pt x)
  let S := univ.filter (fun x : Cell d b => C.anchor x)
  obtain ⟨x,hx⟩ := C.anchor_nonempty b
  have hs : S.Nonempty := ⟨x,mem_filter.mpr ⟨mem_univ _,hx⟩⟩
  obtain ⟨c,v,_,hv⟩ := (Arm.wChain_positive ha.1 ha.pos b).poisson r x
  have hc : C.Vstar - C.D.wValue b ι = c := by
    have he := Arm.mean_residual ha.1 ι 0
    rw [hp.2.2.2.1,zero_mul,add_zero] at he
    exact he.symm.trans ((Arm.atom_balanced ha.1 ι).gain hv)
  obtain ⟨y,hy,hm⟩ := exists_min_image S v hs
  let g := fun m => if h : ValidCounts b m then v ⟨m,mem_countSet.mpr h⟩ - v y else 0
  have he (i : Cell d b) : g i.val = v i - v y := by simp [g,i.valid]
  have hgrid : Bias.grid b g = v - (fun _ => v y) := funext he
  have hpg : C.poisson ι g := by
    refine poisson_iff.mpr ⟨fun m h => dite_eq_right h,?_,y,(mem_filter.mp hy).2,
      (he y).trans (sub_self _),fun i hi => ?_⟩
    · intro i
      have hr : C.D.countCost b i.val (wCounts b i.val) = r i := by
        rw [Arm.countCost_eq]
        simp only [r,Arm.residualAt,Cell.pt,i.valid.fraction_eq]
      rw [advantage,← Arm.wChain_apply ha.1,hgrid,map_sub,FinChain.const,Pi.sub_apply,hc,
        hr,he]
      linarith [hv i]
    · exact (sub_nonneg.mpr (hm i (mem_filter.mpr ⟨mem_univ _,hi⟩))).trans_eq (he i).symm
  exact ⟨g,hpg,fun h hh => hh.unique hpg ha⟩

end Construction
end Competing
