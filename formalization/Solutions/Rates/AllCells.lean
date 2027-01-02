module
public import Solutions.Rates.Spread
public import Solutions.Rates.Zeros

/-! Transfer from cuts at one representative per cycle to all count cells.
We allow collisions of representatives. Normalization uses that at least one
atom has mass at least the reciprocal of the grid cardinality. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Real
open scoped Classical
namespace Competing.Arm
variable {d k n t : ℕ} {D : Arm d} {b : Budget} {q e : ℝ} {ι : Initial d b}

def gridCost (D : Arm d) (q : ℝ) (x y : Cell d b) :=
  D.passage q (Cell.pt x) (Cell.pt y)

structure Reps (D : Arm d) (q : ℝ) (b : Budget) where
  L : Finset (Orbit d)
  exactList : ∀ E, E ∈ L ↔ D.orbit q E
  f : Orbit d → Cell d b
  near : ∀ E ∈ L, ∃ z ∈ E, tv (Cell.pt (f E)) z ≤ d/(b.N:ℝ)

theorem finiteChain.reps (h : D.finiteChain q) (hD : D.Stochastic) (b : Budget) :
    Nonempty (D.Reps q b) := by
  have hc (E) (hE : D.orbit q E) : ∃ x : Cell d b, ∃ z ∈ E, tv (Cell.pt x) z ≤ d/(b.N:ℝ) := by
    obtain ⟨z,hz⟩ := hE.nonempty
    obtain ⟨x,hx⟩ := (hE.simplex hD hz).roundCell b
    exact ⟨x,z,hz,by rwa [tv_symm]⟩
  let : Nonempty (Cell d b) := ⟨cellOf (fun _ => ⟨0,hD.1⟩)⟩
  choose! f hf using hc
  have hh := h.orbits hD
  exact ⟨hh.toFinset,fun _ => hh.mem_toFinset,f,fun E hE => hf E (hh.mem_toFinset.mp hE)⟩

def GridChange (D : Arm d) (q : ℝ) (b : Budget) (e : ℝ) :=
  ∀ x y x' y' : V d, simplex x → simplex y → simplex x' → simplex y' →
    tv x x' ≤ d/(b.N:ℝ) → tv y y' ≤ d/(b.N:ℝ) →
      |D.passage q x y - D.passage q x' y'| ≤ e

theorem Compression.gridChange {τ δ : ℝ} (h : D.Compression q n τ e)
    (hD : D.Stochastic) (hP : D.positive) (ha : D.Accurate b δ τ) :
    D.GridChange q b e := by
  intro x y x' y' hx hy hx' hy' ht ht'
  have hh := ha.pos
  exact (passage_change hD hP q hx hy hx' hy' (ht.trans (by linarith [tv_nonneg x x']))
    (ht'.trans (by linarith [tv_nonneg y y'])) ha.mod).trans (by linarith [h.small,h.pos])

namespace Reps
variable (r : D.Reps q b)

def set (x : Cell d b) := ∃ E ∈ r.L, r.f E = x
theorem mem {E} (hE : D.orbit q E) : r.set (r.f E) := ⟨E,(r.exactList _).mpr hE,rfl⟩

theorem cheap (h : D.finiteChain q) (hD : D.Stochastic) (hP : D.positive)
    (hc : D.GridChange q b e) (x : Cell d b) :
    ∃ y, r.set y ∧ D.gridCost q x y ≤ e := by
  obtain ⟨E,hE,hz⟩ := (h.min_zero hD hP x.simplex).1
  obtain ⟨z,hm,ht⟩ := r.near E ((r.exactList _).mpr hE)
  rw [hE.to_eq hD hP x.simplex hm] at hz
  refine ⟨_,r.mem hE,?_⟩
  unfold gridCost
  have hv := hc _ _ _ _ x.simplex (r.f E).simplex x.simplex (hE.simplex hD hm)
    (by rw [tv_self]; positivity) ht
  linarith [abs_le.mp hv]

theorem edge (hD : D.Stochastic) (hP : D.positive) (hc : D.GridChange q b e)
    (E) (hE : E ∈ r.L) (F) (hF : F ∈ r.L) :
    |D.gridCost q (r.f E) (r.f F) - D.between q E F| ≤ e := by
  obtain ⟨x,hx,ht⟩ := r.near _ hE
  obtain ⟨y,hy,ht'⟩ := r.near _ hF
  have he := (r.exactList _).mp hE
  have hf := (r.exactList _).mp hF
  rw [he.between_eq hf hD hP hx hy]
  exact hc _ _ _ _ (r.f E).simplex (r.f F).simplex (he.simplex hD hx) (hf.simplex hD hy) ht ht'

theorem last (hD : D.Stochastic) (hP : D.positive) (hc : D.GridChange q b e)
    {E} (hE : E ∈ r.L) (y : Cell d b) :
    |D.gridCost q (r.f E) y - D.between q E {Cell.pt y}| ≤ e := by
  obtain ⟨x,hx,ht⟩ := r.near _ hE
  have he := (r.exactList _).mp hE
  rw [he.from_eq hD hP hx y.simplex]
  exact hc _ _ _ _ (r.f E).simplex y.simplex (he.simplex hD hx) y.simplex ht
    (by rw [tv_self]; positivity)

def weight (ι : Initial d b) (E : Orbit d) := negLog b (D.massAt ι (r.f E))

theorem spread (h : D.finiteChain q) (hD : D.Stochastic) (hP : D.positive)
    (hc : D.GridChange q b e) (hk : r.L.card ≤ k)
    (hs : (wChain hD b).Scale (D.massAt ι) b (D.gridCost q) D.amp e r.set n t)
    {E F} (hE : E ∈ r.L) (hF : F ∈ r.L) :
    r.weight ι E - D.u q E ≤ r.weight ι F - D.u q F + k*(8*e) := by
  have hu : Cut r.L (D.between q) (D.u q) 0 := by
    intro i hi j hj p hp hp'
    obtain ⟨l,m,hl,hm,h1,h2,h3⟩ := tree_cut h hD hP
      ((r.exactList _).mp hi) ((r.exactList _).mp hj) p hp hp'
    exact ⟨l,(r.exactList _).mpr hl,m,(r.exactList _).mpr hm,h1,h2,by simpa⟩
  have hw : Cut r.L (D.between q) (r.weight ι) (8*e) := by
    apply hs.labels r.f (fun i hi => ⟨i,hi,rfl⟩) (fun _ h => h) _ (r.edge hD hP hc)
    intro i hi
    rw [← ((r.exactList _).mp hi).arc_eq hD hP,arc,ite_eq_left rfl]
  have hp := hs.small.1
  exact (hw.spread hu (by positivity) hE hF).trans (add_le_add_right
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) (by positivity)) _)

theorem all (h : D.finiteChain q) (hD : D.Stochastic) (hP : D.positive)
    (hc : D.GridChange q b e) (hk : r.L.card ≤ k)
    (hs : (wChain hD b).Scale (D.massAt ι) b (D.gridCost q) D.amp e r.set n t)
    (y : Cell d b) :
    |negLog b (D.massAt ι y) - D.rate q (Cell.pt y)| ≤ (8*k + 12:ℝ)*e := by
  have reach (v : Cell d b) : ∃ E ∈ r.L, r.weight ι E + D.gridCost q (r.f E) v ≤
      negLog b (D.massAt ι v) + 7*e := by
    obtain ⟨x,hx,hv⟩ := r.cheap h hD hP hc v
    obtain ⟨_,⟨E,hE,rfl⟩,ha⟩ := hs.arrive v x hx hv
    exact ⟨E,hE,ha⟩
  have hp := hs.small.1
  obtain ⟨E,hE,ha⟩ := reach y
  have he := (r.exactList _).mp hE
  have hsp {i j} (hi : i ∈ r.L) (hj : j ∈ r.L) := r.spread h hD hP hc hk hs hi hj
  apply abs_sub_le_iff.mpr
  constructor
  · obtain ⟨x,hx⟩ := hs.small_weight y
    obtain ⟨F,hF,hb⟩ := reach x
    obtain ⟨G,hG,hg⟩ := rate_min h hD ⟨_,he⟩ (Cell.pt y)
    have hG' := (r.exactList _).mpr hG
    have hg' : negLog b (D.massAt ι y) ≤ r.weight ι G + D.gridCost q (r.f G) y + 2*e :=
      hs.transfer (r.f G) y
    have hf : 0 ≤ D.gridCost q (r.f F) x := passage_nonneg hD hP ..
    linarith [u_nonneg h hD ((r.exactList _).mp hF),hsp hG' hF,abs_le.mp (r.last hD hP hc hG' y)]
  · obtain ⟨F,hF,hf⟩ := minimizing_exists h hD ⟨E,he⟩
    have hf' : 0 ≤ r.weight ι F := negLog_nonneg (hs.pos _) (hs.stationary.le_one _)
    linarith [rate_le h hD he (Cell.pt y),hsp ((r.exactList _).mpr hF) hE,
      abs_le.mp (r.last hD hP hc hE y)]

end Reps
end Competing.Arm
