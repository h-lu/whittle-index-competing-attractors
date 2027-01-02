module
public import Solutions.Excursion.Paths

/-! Uniform cheap entrances on compact quota sets, without a supplied
affine list. Each point needs just one zero-action route to the interior
(relative to the simplex) of the fixed target. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Filter Topology Real
open scoped Classical
namespace Competing
variable {d : ℕ} {D : Arm d} {b : Budget} {e : ℝ} {S : Set ℝ} {Y : Set (V d)}

def Arm.access (D : Arm d) (S : Set ℝ) (Y : Set (V d)) :=
  ∀ q ∈ S, ∀ x, simplex x → ∃ y, simplex y ∧ D.passage q x y = 0 ∧
    ∃ r : ℝ, 0 < r ∧ ball y r ⊆ Y

namespace Arm.access
variable (ha : D.access S Y) (hD : D.Stochastic) (hp : D.positive) (hS : IsCompact S)
include ha hD hp

omit hS in
theorem local_hit (he : 0 < e) {p : ℝ × V d} (h : p ∈ S ×ˢ {z | simplex z}) :
    ∃ U ∈ 𝓝 p, ∃ k, ∀ᶠ b in budgets S, ∀ x : Cell d b, (b.alpha,Cell.pt x) ∈ U →
      ∃ y : Cell d b, Cell.isIn Y y ∧ b.decay e ≤ (wChain hD b).hit y k x := by
  obtain ⟨y,hy,hz,r,hr,hs⟩ := ha p.1 h.1 p.2 h.2
  have he' : 0 < e/4 := by positivity
  obtain ⟨n,hn⟩ := Route.approx D p.1 h.2 hy he'
  rw [hz,zero_add] at hn
  obtain ⟨τ,ht,ht',hv⟩ := small_rat n (half_pos he) he
  obtain ⟨δ,N,hδ,_⟩ := Alg.PassPack.sizes D ht n
  have hδ' : (0:ℝ) < δ := hδ.2.1
  have ht'' : (0:ℝ) < τ := Rat.cast_pos.mpr ht
  let U := {z : ℝ × V d | |z.1-p.1| < δ ∧ tv p.2 z.2 < δ}
  have ho : IsOpen U := (isOpen_lt (show Continuous (fun z : ℝ × V d => |z.1 - p.1|) by fun_prop)
    (continuous_const (y := (δ:ℝ)))).inter
    (isOpen_lt (show Continuous (fun z : ℝ × V d => tv p.2 z.2) by unfold tv; fun_prop)
    (continuous_const (y := (δ:ℝ))))
  refine ⟨U,ho.mem_nhds (by simp [U,hδ']),n,?_⟩
  filter_upwards [(budgets.grow S).eventually (eventually_ge_atTop N),budgets.grid S d hr]
    with b hb hg
  intro x hx
  have hc := hδ.sound hp ht'' hb
  have hm : D.stepMod * √(δ:ℝ) ≤ (τ:ℝ)/4 :=
    (mul_le_mul_of_nonneg_left (sqrt_le_sqrt (le_add_of_nonneg_right (by positivity :
      (0:ℝ) ≤ 2*(d/(b.N:ℝ))))) (stepMod_nonneg hp)).trans hc.mod
  have ha := hn.source hD hp x.simplex (le_of_lt hx.2) hm
  obtain ⟨z,htz⟩ := hy.roundCell b
  refine ⟨z,hs ⟨z.simplex,by rw [tv_symm]; exact htz.trans hg.le⟩,
    (b.decay_anti.antitone ?_).trans (ha.hit hD hp hc hx.1 (by rw [tv_self]; positivity) htz)⟩
  linarith

include hS

theorem hit (he : 0 < e) :
    ∃ k, ∀ᶠ b in budgets S, ∀ x : Cell d b,
      ∃ y : Cell d b, Cell.isIn Y y ∧ b.decay e ≤ (wChain hD b).hit y k x := by
  let P := fun (U : Set (ℝ × V d)) => ∃ k, ∀ᶠ b in budgets S, ∀ x : Cell d b,
    (b.alpha,Cell.pt x) ∈ U → ∃ y : Cell d b, Cell.isIn Y y ∧
      b.decay e ≤ (wChain hD b).hit y k x
  have hh : P (S ×ˢ {z | simplex z}) := by
    apply (hS.prod (simplex_compact d)).induction_on (p := P)
    · exact ⟨0,.of_forall fun _ _ hx => hx.elim⟩
    · rintro U V h ⟨k,hk⟩
      exact ⟨k,hk.mono fun _ hb x hx => hb x (h hx)⟩
    · rintro U V ⟨k,hk⟩ ⟨l,hl⟩
      refine ⟨max k l,?_⟩
      filter_upwards [hk,hl] with b h1 h2
      rintro x (h|h)
      · obtain ⟨y,hy,hb⟩ := h1 x h
        exact ⟨y,hy,hb.trans ((wChain hD b).hit_mono y (le_max_left ..) _)⟩
      obtain ⟨y,hy,hb⟩ := h2 x h
      exact ⟨y,hy,hb.trans ((wChain hD b).hit_mono y (le_max_right ..) _)⟩
    intro p hp'
    obtain ⟨U,hu,ht⟩ := ha.local_hit hD hp he hp'
    exact ⟨U,mem_nhdsWithin_of_mem_nhds hu,ht⟩
  obtain ⟨k,hk⟩ := hh
  exact ⟨k,(hk.and (budgets.quota S)).mono fun b hb x => hb.1 x ⟨hb.2,x.simplex⟩⟩

theorem duration (he : 0 < e) :
    ∀ᶠ b in budgets S, (wChain hD b).absorbing (Cell.isIn Y) ∧
      ∀ x : Cell d b, (wChain hD b).duration (Cell.isIn Y) x ≤ b.decay (-e) := by
  obtain ⟨k,hk⟩ := ha.hit hD hp hS (half_pos he)
  filter_upwards [hk,(budgets.exponential S (half_pos he)).eventually
    (eventually_ge_atTop (k+1:ℝ))] with b hb hn
  let z : Cell d b := cellOf (fun _ => ⟨0,hD.1⟩)
  let Q := wChain hD b
  obtain ⟨x,_,hx⟩ := exists_max_image univ (Q.duration (Cell.isIn Y)) ⟨z,mem_univ _⟩
  obtain ⟨y,hy,hv⟩ := hb x
  have h := Arm.absorbing hD hp (S := Y) (x := y) hy
  have hm := h.upper (x := x) (fun i => hx i (mem_univ _)) hy k
  refine ⟨h,fun i => (hx i (mem_univ i)).trans ?_⟩
  apply le_of_mul_le_mul_right _ (b.decay_pos (e/2))
  rw [← b.decay_add,show -e + e/2 = -(e/2) by ring,b.decay_neg]
  exact (mul_le_mul_of_nonneg_left hv (h.nonneg x)).trans (hm.trans hn)

end Arm.access
end Competing
