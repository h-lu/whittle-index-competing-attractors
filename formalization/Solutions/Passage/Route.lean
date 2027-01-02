module
public import Solutions.Lemma3_3

/-! Positive-length cost-bounded paths. The recursive view has no
zero-length constructor. It is equivalent for infima to the frozen sum. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset
namespace Competing.Arm
variable {d : ℕ} {D : Arm d} {q : ℝ} {x y z : V d} {n m : ℕ} {a b : ℝ}

inductive Route (D : Arm d) (q : ℝ) : V d → V d → ℕ → ℝ → Prop
  | one {x y : V d} {a : ℝ} (hx : simplex x) (hy : simplex y) (bound : D.oneCost q x y ≤ a) :
      D.Route q x y 1 a
  | cons {x y z : V d} {n : ℕ} {a b : ℝ} (hx : simplex x) (tail : D.Route q y z n b)
      (bound : D.oneCost q x y + b ≤ a) : D.Route q x z (n+1) a

def pathSum (D : Arm d) (q : ℝ) (n : ℕ) (p : ℕ → V d) :=
  ∑ j ∈ range n, D.oneCost q (p j) (p (j+1))

def values (D : Arm d) (q : ℝ) (x y : V d) :=
  {c | ∃ n : ℕ, ∃ p : ℕ → V d, 0 < n ∧ p 0 = x ∧ p n = y ∧
    (∀ j ≤ n, simplex (p j)) ∧ c = D.pathSum q n p}

namespace Route

theorem start (h : D.Route q x y n a) : simplex x := by cases h <;> assumption

theorem finish (h : D.Route q x y n a) : simplex y := by induction h <;> assumption

theorem pos (h : D.Route q x y n a) : 0 < n := by cases h <;> omega

theorem nonneg (h : D.Route q x y n a) (hD : D.Stochastic) (hP : D.positive) : 0 ≤ a := by
  induction h with
  | one hx hy he => exact (oneCost_nonneg hD hP _ hx hy).trans he
  | cons hx ht he ih => exact (add_nonneg (oneCost_nonneg hD hP _ hx ht.start) ih).trans he

theorem mono (h : D.Route q x y n a) (he : a ≤ b) : D.Route q x y n b := by
  cases h with
  | one hx hy ha => exact .one hx hy (ha.trans he)
  | cons hx ht ha => exact .cons hx ht (ha.trans he)

theorem append (h : D.Route q x y n a) (h' : D.Route q y z m b) :
    D.Route q x z (n+m) (a+b) := by
  induction h with
  | one hx _ ha =>
    rw [Nat.add_comm]
    exact .cons hx h' (by linarith)
  | cons hx ht ha ih =>
    rw [Nat.succ_add]
    exact .cons hx (ih h') (by linarith)

theorem realize (h : D.Route q x y n a) : ∃ p : ℕ → V d, p 0 = x ∧ p n = y ∧
    (∀ j ≤ n, simplex (p j)) ∧ D.pathSum q n p ≤ a := by
  induction h with
  | @one x y a hx hy he =>
    refine ⟨fun j => if j = 0 then x else y,by simp,by simp,?_,?_⟩
    · intro j _
      dsimp
      split <;> assumption
    · simpa [pathSum] using he
  | @cons x y z n a b hx ht he ih =>
    obtain ⟨p,h₀,h₁,hp,hb⟩ := ih
    let u : ℕ → V d := fun j => Nat.casesOn (motive := fun _ => V d) j x p
    refine ⟨u,rfl,h₁,?_,?_⟩
    · intro j hj
      cases j with
      | zero => exact hx
      | succ i => exact hp i (Nat.le_of_succ_le_succ hj)
    · rw [pathSum,sum_range_succ']
      change D.pathSum q n p + D.oneCost q x (p 0) ≤ a
      rw [h₀]
      linarith

theorem of_path (D : Arm d) (q : ℝ) (p : ℕ → V d) (hn : 0 < n)
    (hp : ∀ j ≤ n, simplex (p j)) : D.Route q (p 0) (p n) n (D.pathSum q n p) := by
  induction n generalizing p with
  | zero => omega
  | succ n ih =>
    rw [pathSum,sum_range_succ',add_comm (G := ℝ)]
    by_cases h : n = 0
    · subst n
      apply one (hp _ (by omega)) (hp _ (by omega))
      simp
    · exact .cons (hp 0 (by omega)) (ih (fun i => p (i+1)) (by omega)
        (fun j hj => hp (j+1) (by omega))) le_rfl

theorem witness (h : D.Route q x y n a) : ∃ w ∈ D.values q x y, w ≤ a := by
  obtain ⟨p,hp,he,hs,ht⟩ := h.realize
  exact ⟨_,⟨n,p,h.pos,hp,he,hs,rfl⟩,ht⟩

theorem of_mem (h : a ∈ D.values q x y) : ∃ n, D.Route q x y n a := by
  obtain ⟨n,p,hn,rfl,rfl,hp,rfl⟩ := h
  exact ⟨n,of_path D q p hn hp⟩

theorem lower (hD : D.Stochastic) (hP : D.positive) (q : ℝ) (x y : V d) :
    BddBelow (D.values q x y) := by
  refine ⟨0,fun a ha => ?_⟩
  obtain ⟨_,h⟩ := of_mem ha
  exact h.nonneg hD hP

theorem cost (h : D.Route q x y n a) (hD : D.Stochastic) (hP : D.positive) :
    D.passage q x y ≤ a := by
  obtain ⟨w,hw,he⟩ := h.witness
  exact (csInf_le (lower hD hP q x y) hw).trans he

theorem approx (D : Arm d) (q : ℝ) (hx : simplex x) (hy : simplex y)
    {ε : ℝ} (he : 0 < ε) : ∃ n, D.Route q x y n (D.passage q x y + ε) := by
  have hn : (D.values q x y).Nonempty := by
    obtain ⟨_,hw,_⟩ := (one (D := D) (q := q) hx hy le_rfl).witness
    exact ⟨_,hw⟩
  obtain ⟨a,ha,hl⟩ := exists_lt_of_csInf_lt hn (lt_add_of_pos_right (D.passage q x y) he)
  obtain ⟨n,hh⟩ := of_mem ha
  exact ⟨n,hh.mono hl.le⟩

end Route

theorem passage_le (hD : D.Stochastic) (hP : D.positive) (q : ℝ) (hx : simplex x) (hy : simplex y) :
    D.passage q x y ≤ D.oneCost q x y := (Route.one hx hy le_rfl).cost hD hP

theorem passage_cap (hD : D.Stochastic) (hP : D.positive) (q : ℝ) (hx : simplex x) (hy : simplex y) :
    D.passage q x y ≤ D.amp := (passage_le hD hP q hx hy).trans (oneCost_cap hD hP q hx hy)

theorem passage_triangle (hD : D.Stochastic) (hP : D.positive) (q : ℝ)
    (hx : simplex x) (hy : simplex y) (hz : simplex z) :
    D.passage q x z ≤ D.passage q x y + D.passage q y z := by
  apply le_of_forall_pos_le_add
  intro ε he
  obtain ⟨_,h⟩ := Route.approx D q hx hy (half_pos he)
  obtain ⟨_,h'⟩ := Route.approx D q hy hz (half_pos he)
  linarith [(h.append h').cost hD hP]

end Competing.Arm
