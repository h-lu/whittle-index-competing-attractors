module
public import Solutions.Capacity.Return

/-! Deterministic margins needed for the capacity comparison. All
probabilistic estimates are deduced on the actual population grid. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter Topology Real Finset
open scoped Classical
namespace Competing.Capacity
open Support Candidate FinChain
variable {d : ℕ} {C : Construction d} {D : Arm d} {b : Budget} {e δ q : ℝ}
  {n : ℕ} {Q : FinChain (State d)} {r : ℝ → ℝ} {x : V d}

structure Margin (C : Construction d) (Q : FinChain (State d)) (q r δ : ℝ) : Prop where
  wide : C.a - q ≤ r
  base : (C.radius : ℝ) ≤ r
  first : before C.π C.D₀ + r ≤ q
  last : q + r ≤ through C.π C.C₁
  far : (C.triggerRadius : ℝ) + r < tv (realVec C.center) C.π
  gap : C.capRate q + δ ≤ 2*r^2
  inner : ∀ x ∈ ball C.π r, tv (Q.clone.fluid q x) C.π + need C q x + δ ≤ C.a - q

structure Zone (C : Construction d) (Q : FinChain (State d)) (n : ℕ)
    (r : ℝ → ℝ) (δ : ℝ) : Prop where
  good : C.arm.good
  price : prices C
  regions : Candidate.regions C
  nontrivial : C.J.nontrivial
  full : ∀ i, 0 < C.π i
  rows : C.basic Q
  length : 0 < n
  reset : ∀ i j, (Q.mat^n) i j = C.π j
  positive : 0 < δ
  margins : ∀ q ∈ C.J.closed, Margin C Q q (r q) δ

def area (C : Construction d) (r : ℝ → ℝ) (x : Cell d b) :=
  Cell.pt x ∈ ball C.π (r b.alpha)

namespace Zone
variable (h : Zone C Q n r δ)
include h

theorem radius (hq : q ∈ C.J.closed) : 0 < r q :=
  h.regions.radius.trans_le (h.margins _ hq).base

theorem contains (hq : b.alpha ∈ C.J.closed) (i : Cell d b) (hi : C.base i) : area C r i :=
  ⟨i.simplex,hi.2.trans (h.margins _ hq).base⟩

theorem off (hq : b.alpha ∈ C.J.closed) (i : Cell d b) (hi : area C r i) : ¬ C.marker i := by
  intro hm
  have hv := hm.2
  rw [tv_symm] at hv
  exact (h.margins _ hq).far.not_ge
    ((tv_triangle _ (Cell.pt i) _).trans (add_le_add hv hi.2))

theorem fits (hq : q ∈ C.J.closed) (hx : x ∈ ball C.π (r q)) : Fits C q x := by
  have hπ := h.regions.2.2.1
  have h1 : before x C.D₀ - before C.π C.D₀ ≤ r q := (hx.1.part hπ _).trans hx.2
  have h2 := hπ.through_tv hx.1 C.C₁
  rw [tv_symm] at h2
  exact ⟨hx.1,by linarith [(h.margins _ hq).first],by linarith [hx.2,(h.margins _ hq).last]⟩

theorem center (hq : q ∈ C.J.closed) (hx : x ∈ ball C.π (r q)) :
    tv (Q.clone.fluid q x) C.π + δ ≤ C.a - q ∧
    tv (C.D.fluid q x) C.π + δ ≤ C.a - q := by
  have hv := (h.margins _ hq).inner x hx
  have hu := (h.fits hq hx).distance h.price h.regions h.full hq h.rows h.good.1
  constructor
  · linarith [show 0 ≤ need C q x from le_max_right ..]
  linarith [tv_triangle (C.D.fluid q x) (Q.clone.fluid q x) C.π]

theorem clean (hq : b.alpha ∈ C.J.closed) {i : Cell d b}
    (hx : tv x C.π + δ ≤ C.a - b.alpha) (hi : tv (Cell.pt i) x < δ) :
    area C r i ∧ C.short i = 0 := by
  have hv : tv (Cell.pt i) C.π ≤ C.a - b.alpha :=
    (tv_triangle _ x _).trans (by linarith)
  refine ⟨⟨i.simplex,hv.trans (h.margins _ hq).wide⟩,?_⟩
  have hu := h.regions.2.2.1.through_tv i.simplex C.D₀
  rw [tv_symm] at hu
  change C.a - _ ≤ _ at hu
  rw [C.short_eq,max_eq_right (by linarith : b.alpha - through (Cell.pt i) C.D₀ ≤ 0)]

theorem step (hq : b.alpha ∈ C.J.closed) (hx : tv x C.π + δ ≤ C.a - b.alpha)
    {i : Cell d b} {P : FinChain (Cell d b)} (hh : P.inside 1 i (Cell.near x δ) e) :
    P.T C.short i ≤ e ∧ P.T (miss (area C r)) i ≤ e := by
  have ht := hh.upper (f := C.short) (c := 0) zero_le_one
    (fun _ hi => (h.clean hq hx hi).2.le) (fun j => by simpa using (C.short_unit b).2 j)
  have hu := hh.mono (R := area C r) (fun _ hj => (h.clean hq hx hj).1) le_rfl
  rw [inside,pow_one] at hu
  exact ⟨by simpa using ht,hu⟩

theorem agrees (hq : b.alpha ∈ C.J.closed) (i : Cell d b) (hi : area C r i) :
    C.rRule i = whittle i ∧ C.bRule i = whittle i ∧
    C.wCost i = C.cheapest * C.short i := by
  have hh := h.fits hq hi
  refine ⟨hh.perm_counts h.price.1,C.bWhittle i (h.off hq i hi),?_⟩
  rw [C.wCost_eq,C.short_eq]
  exact hh.residual h.price h.regions h.full hq

end Zone
end Competing.Capacity
