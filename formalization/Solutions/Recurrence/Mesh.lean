module
public import Solutions.Recurrence.Grid
public import Solutions.Recurrence.Rational

/-! A finite grid and a table containing the transitive closure of
its short-error edges. Diagonal entries require strict enclosure. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Relation Function Filter Topology
open scoped Classical
namespace Competing

def gridRadius (d n : ℕ) : ℝ := d * meshError n

theorem gridRadius_pos {d : ℕ} (hd : 0 < d) (n : ℕ) : 0 < gridRadius d n :=
  mul_pos (by exact_mod_cast hd) (meshError_pos _)

theorem gridRadius_lim (d : ℕ) : Tendsto (gridRadius d) atTop (𝓝 0) := by
  change Tendsto (fun n => (d:ℝ)*meshError n) atTop (𝓝 0)
  simpa using meshError_tendsto.const_mul (d:ℝ)

theorem gridRound (d n : ℕ) : ∃ f : V d → Grid d (n+1), ∀ x, simplex x →
    simplex (Grid.pt (f x)) ∧ tv (Grid.pt (f x)) x ≤ gridRadius d n := by
  apply Classical.axiomOfChoice (r := fun (x : V d) (m : Grid d (n+1)) =>
    simplex x → simplex (Grid.pt m) ∧ tv (Grid.pt m) x ≤ gridRadius d n)
  intro x
  by_cases hx : simplex x
  · obtain ⟨m,_,hm,ht⟩ := Grid.round hx (Nat.succ_pos n)
    exact ⟨m,fun _ => ⟨hm,by simpa [gridRadius,meshError,div_eq_mul_inv] using ht⟩⟩
  · exact ⟨fun _ => 0,fun h => False.elim (hx h)⟩

namespace Arm
variable {d k n : ℕ} {D : Arm d} {q r : ℝ} {a : Fin k → V d}
  {R : Grid d (n+1) → Grid d (n+1) → Prop}

def mesh (D : Arm d) (q r : ℝ) (a : Fin k → V d) (n : ℕ)
    (R : Grid d (n+1) → Grid d (n+1) → Prop) : Prop :=
  (∀ x y, D.jump q ((flowL d + 2 : ℝ) * gridRadius d n) (Grid.pt x) (Grid.pt y) → R x y) ∧
  (∀ x y z, R x y → R y z → R x z) ∧
  ∀ x, R x x → ∃ i, tv (Grid.pt x) (a i) + gridRadius d n < r

theorem mesh.sound (h : D.mesh q r a n R) (hD : D.Stochastic) : D.capture q r a := by
  obtain ⟨f,hf⟩ := gridRound d n
  have hl (x y : V d) (he : D.jump q (gridRadius d n) x y) : R (f x) (f y) := by
    obtain ⟨hx,hx'⟩ := hf x he.1
    obtain ⟨hy,hy'⟩ := hf y he.2.1
    refine h.1 _ _ ⟨hx,hy,?_⟩
    have hh := (flow_lip hD q (Grid.pt (f x)) x).trans
      (mul_le_mul_of_nonneg_left hx' (flowL_pos d).le)
    rw [tv_symm] at hh
    linarith [tv_triangle (Grid.pt (f y)) y (D.fluid q (Grid.pt (f x))),
      tv_triangle y (D.fluid q x) (D.fluid q (Grid.pt (f x))),he.2.2]
  have hw (x y : V d) (ht : TransGen (D.jump q (gridRadius d n)) x y) : R (f x) (f y) := by
    induction ht with
    | single h₁ => exact hl _ _ h₁
    | tail _ h₁ ih => exact h.2.1 _ _ _ ih (hl _ _ h₁)
  refine ⟨_,gridRadius_pos hD.1 n,fun x hx => ?_⟩
  obtain ⟨i,hi⟩ := h.2.2 _ (hw x x hx)
  refine ⟨i,?_⟩
  have ht := (hf x hx.valid).2
  rw [tv_symm] at ht
  linarith [tv_triangle x (Grid.pt (f x)) (a i)]

theorem mesh.complete (hD : D.Stochastic) (hr : 0 < r)
    (ha : ∀ x, D.chain q x → ∃ i, x = a i) :
    ∃ n, ∃ R, D.mesh q r a n R := by
  let S := ⋃ i, {x | tv x (a i) < r/2}
  have hs : IsOpen S := by
    apply isOpen_iUnion
    intro i
    exact isOpen_lt (show Continuous (fun x => tv x (a i)) by unfold tv; fun_prop)
      continuous_const
  have hsub (x) (hx : D.chain q x) : x ∈ S := by
    obtain ⟨i,rfl⟩ := ha x hx
    exact Set.mem_iUnion.mpr ⟨i,by simpa using half_pos hr⟩
  obtain ⟨ε,hε,h⟩ := enclosure hD q hs hsub
  have hh : Tendsto (fun n => (flowL d + 2:ℝ)*gridRadius d n) atTop (𝓝 0) := by
    simpa using (gridRadius_lim d).const_mul (flowL d + 2:ℝ)
  obtain ⟨n,hen,hn⟩ := ((hh.eventually (gt_mem_nhds hε)).and
    ((gridRadius_lim d).eventually (gt_mem_nhds (half_pos hr)))).exists
  let e := (flowL d + 2:ℝ)*gridRadius d n
  let edge := fun x y : Grid d (n+1) => D.jump q e (Grid.pt x) (Grid.pt y)
  refine ⟨n,TransGen edge,fun _ _ he => .single he,fun _ _ _ h₁ h₂ => h₁.trans h₂,?_⟩
  intro x hx
  have hc : D.circle q e (Grid.pt x) :=
    TransGen.lift (p := D.jump q e) Grid.pt (fun _ _ hh => hh) x x hx
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (h _ (hc.mono (le_of_lt hen)))
  exact ⟨i,(add_lt_add (show tv (Grid.pt x) (a i) < r/2 from hi) hn).trans_eq (add_halves _)⟩

theorem finiteChain.frame (hf : D.finiteChain q) (hD : D.Stochastic)
    (ha : Injective a) (hc : ∀ x, D.chain q x ↔ ∃ i, x = a i) :
    ∃ r : ℚ, D.frame q r a := by
  have h (i) : D.chain q (a i) := (hc _).mpr ⟨i,rfl⟩
  obtain ⟨δ,hδ,hsep⟩ := finite_sep hf
  have he : Tendsto (fun n => (flowL d + 4:ℝ)*meshError n) atTop (𝓝 0) := by
    simpa using meshError_tendsto.const_mul (flowL d + 4:ℝ)
  have hm : ∀ᶠ n in atTop, ∀ i, Margins q (meshError n) (a i) :=
    eventually_all.mpr fun i => small_margins (h i).1 _
  obtain ⟨n,hn,hn'⟩ := ((he.eventually (gt_mem_nhds hδ)).and hm).exists
  refine ⟨1/(n+1:ℚ),?_⟩
  rw [show ((1/(n+1:ℚ):ℚ):ℝ) = meshError n by simp [meshError]]
  refine ⟨meshError_pos _,fun i => ⟨(h i).1,hn' i,(hc _).mp ((h i).next hD),?_⟩,
    fun i j hij => lt_trans hn (hsep _ (h i) _ (h j) (ha.ne hij))⟩
  obtain ⟨x,hx,hx'⟩ := (h i).prev hD
  obtain ⟨j,rfl⟩ := (hc _).mp hx
  exact ⟨j,hx'⟩

end Arm
variable {d : ℕ} {A : RationalArm d}

theorem RationalArm.enumeration (hD : A.real.Stochastic) {q : ℚ} (hq : (q:ℝ) ∈ Set.Icc 0 1)
    (hf : A.real.finiteChain q) :
    ∃ k, ∃ a : Fin k → QVec d, Injective (fun i => realVec (a i)) ∧
      ∀ x, A.real.chain q x ↔ ∃ i, x = realVec (a i) := by
  let S := {x // A.real.chain q x}
  let : Fintype S := Set.Finite.fintype hf
  let e := (Fintype.equivFin S).symm
  choose a ha using fun i => RationalArm.rational_site hD hq hf (e i).property
  refine ⟨_,a,fun i j he => e.injective (Subtype.ext ((ha i).trans (he.trans (ha j).symm))),?_⟩
  intro x
  constructor
  · intro hx
    obtain ⟨i,hi⟩ := e.surjective (⟨x,hx⟩ : S)
    exact ⟨i,by rw [← ha,hi]⟩
  · rintro ⟨i,rfl⟩
    rw [← ha]
    exact (e i).property

end Competing
