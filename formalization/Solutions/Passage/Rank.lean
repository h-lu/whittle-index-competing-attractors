module
public import Solutions.Passage.Sandwich
public import Solutions.Algorithms.Mesh

/-! A finite transitive edge table supplies a bounded rank. Use the
reflexive successor set, so even an arrow to a vertex on a cycle gives
strict decrease from any vertex not on a cycle. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Filter Function Relation Topology
open scoped Classical
namespace Competing
variable {X : Type} [Fintype X]

def successors (R : X → X → Prop) (x : X) := univ.filter fun y => y = x ∨ R x y

theorem successors_lt {R : X → X → Prop} (hR : ∀ x y z, R x y → R y z → R x z)
    {x y : X} (h : R x y) (h' : ¬R x x) : (successors R y).card < (successors R x).card := by
  have hx (x y) : y ∈ successors R x ↔ y = x ∨ R x y := by simp [successors]
  apply card_lt_card
  constructor
  · intro z hz
    apply (hx _ _).mpr
    rcases (hx _ _).mp hz with rfl|hz
    · exact .inr h
    exact .inr (hR _ _ _ h hz)
  · intro hn
    rcases (hx _ _).mp (hn ((hx x x).mpr (.inl rfl))) with rfl|hy
    · exact h' h
    exact h' (hR _ _ _ h hy)

def rankBound (d n : ℕ) := (n+2)^d

namespace Arm
variable {d n k : ℕ} {D : Arm d} {q q' r : ℝ} {a : Fin k → V d}
  {R : Grid d (n+1) → Grid d (n+1) → Prop}

theorem mesh.guard (hm : D.mesh q' r a n R) (hD : D.Stochastic) (hr : 0 < r)
    (hq : flowL d * |q-q'| ≤ gridRadius d n/2) :
    Nonempty (D.Guard q k r (rankBound d n) (gridRadius d n/2)) := by
  obtain ⟨f,hf⟩ := gridRound d n
  let rank := fun x => ((successors R (f x)).card:ℝ)
  have hb (x) : rank x ≤ rankBound d n := by
    have ht : (successors R (f x)).card ≤ rankBound d n := by
      simpa [rankBound,Grid,State,Fintype.card_fun] using (successors R (f x)).card_le_univ
    unfold rank
    exact_mod_cast ht
  refine ⟨a,rank,hr,by positivity,half_pos (gridRadius_pos hD.1 n),
    fun x _ => ⟨by unfold rank; positivity,hb x⟩,?_⟩
  intro x y hx hy hs he
  obtain ⟨hv,hv'⟩ := hf x hx
  obtain ⟨hw,hw'⟩ := hf y hy
  have noLoop : ¬ R (f x) (f x) := by
    intro h
    obtain ⟨i,hi⟩ := hm.2.2 _ h
    exact (hs i).not_gt ((tv_triangle x (Grid.pt (f x)) (a i)).trans_lt
      (by linarith [tv_symm x (Grid.pt (f x))]))
  have ha : R (f x) (f y) := by
    refine hm.1 _ _ ⟨hv,hw,?_⟩
    have hl := flow_bound hD q q' x (Grid.pt (f x))
    rw [tv_symm x (Grid.pt (f x))] at hl
    linarith [mul_le_mul_of_nonneg_left hv' (flowL_pos d).le,
      tv_triangle (Grid.pt (f y)) y (D.fluid q' (Grid.pt (f x))),
      tv_triangle y (D.fluid q x) (D.fluid q' (Grid.pt (f x)))]
  have hs' := successors_lt hm.2.1 ha noLoop
  unfold rank
  exact_mod_cast Nat.succ_le_of_lt hs'

theorem circle.quota (hD : D.Stochastic) {x : V d} {ε : ℝ} (hx : D.circle q ε x) (q' : ℝ) :
    D.circle q' (ε + flowL d*|q-q'|) x := by
  apply map_circular id _ hx
  intro v w hv _ _
  refine ⟨hv.1,hv.2.1,?_⟩
  apply (tv_triangle _ (D.fluid q v) _).trans
  exact add_le_add hv.2.2 (by simpa using flow_bound hD q q' v v)

theorem mesh.from_circles (h : ∀ x, D.circle q ((flowL d+2:ℝ)*gridRadius d n) x →
    ∃ i, tv x (a i) + gridRadius d n < r) : ∃ R, D.mesh q r a n R := by
  let e := (flowL d+2:ℝ)*gridRadius d n
  let edge := fun x y : Grid d (n+1) => D.jump q e (Grid.pt x) (Grid.pt y)
  refine ⟨TransGen edge,fun _ _ he => .single he,fun _ _ _ h₁ h₂ => h₁.trans h₂,fun x hx => ?_⟩
  exact h _ (TransGen.lift (p := D.jump q e) Grid.pt (fun _ _ hh => hh) x x hx)

end Arm
end Competing
