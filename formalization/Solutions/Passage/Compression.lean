module
public import Solutions.Passage.Hitting

/-! Deterministic guarantees shared by the variational and probability estimates. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Real
namespace Competing.Arm
variable {d k n : ℕ} {D : Arm d} {q q' τ η ε r u B δ : ℝ} {x y x' y' : V d}

structure Compression (D : Arm d) (q : ℝ) (n : ℕ) (τ η : ℝ) : Prop where
  length : 0 < n
  pos : 0 < τ
  budget : (n+1:ℝ)*τ ≤ η/4
  near : ∀ x y, simplex x → simplex y →
    ∃ m ≤ n, D.Route q x y m (D.passage q x y + η/2)
  lower : ∀ x y a, D.Descent q τ (fun _ => True) x y a → D.passage q x y ≤ a + η/2

def lengthBound (k : ℕ) (B u M : ℝ) := 1+B+(B+1)*(k+(M+1)/u^2)

theorem Guard.compression (g : D.Guard q k r B u) (hD : D.Stochastic) (hP : D.positive)
    (hn : 0 < n) (hτ : 0 < τ) (ht : τ ≤ u^2) (ht' : τ ≤ 1) (he : 0 ≤ ε)
    (hs : D.stepMod * √(2*r) ≤ ε) (hb : lengthBound k B u D.amp ≤ n)
    (hc : (n+1:ℝ)*τ ≤ η/4) (hc' : k*ε ≤ η/4) : D.Compression q n τ η := by
  have h (x y a) (ha : a ≤ D.amp+1) (hd : D.Descent q τ (fun _ => True) x y a) :
      ∃ m ≤ n, D.Route q x y m (a+n*τ+k*ε) := by
    have hd' : D.Descent q τ (g.allow univ) x y a := hd.mono fun _ _ _ _ => mem_univ _
    have hcap : g.capacity univ x a ≤ n := by
      refine le_trans ?_ hb
      simp only [Guard.capacity,card_univ,Fintype.card_fin,lengthBound]
      exact add_le_add (by linarith [(g.range x hd.valid.1).2])
        (mul_le_mul_of_nonneg_left (add_le_add_right
          (div_le_div_of_nonneg_right ha (sq_nonneg u)) _) (by linarith [g.limit]))
    simpa only [card_univ,Fintype.card_fin] using g.shorten hD hP hτ.le ht he hs hd' hcap
  refine ⟨hn,hτ,hc,?_,?_⟩
  · intro x y hx hy
    obtain ⟨_,hr⟩ := Route.approx D q hx hy hτ
    obtain ⟨m,hm,hw⟩ := h _ _ _ (add_le_add (passage_cap hD hP q hx hy) ht')
      (hr.descent hD hP hτ.le (fun _ => trivial))
    exact ⟨m,hm,hw.mono (by linarith)⟩
  · intro x y a hd
    by_cases ha : a ≤ D.amp + 1
    · obtain ⟨_,_,hw⟩ := h _ _ _ ha hd
      linarith [hw.cost hD hP]
    have hy : simplex y := by
      clear ha
      induction hd with
      | one _ hy _ _ _ => exact hy
      | cons _ _ _ _ _ ih => exact ih
    linarith [passage_cap hD hP q hd.valid.1 hy,mul_nonneg
      (Nat.cast_nonneg (α := ℝ) n) hτ.le]

namespace Compression
variable (h : D.Compression q n τ η)

include h in
theorem small : τ ≤ η/4 := by
  nlinarith [h.budget,h.pos,Nat.cast_nonneg (α := ℝ) n]

include h in
theorem budget' {m : ℕ} (hm : m ≤ n) : m*τ ≤ η/4 :=
  (mul_le_mul_of_nonneg_right (show (m:ℝ) ≤ n+1 by
    exact le_trans (by exact_mod_cast hm : (m:ℝ) ≤ n) (le_add_of_nonneg_right one_pos.le))
    h.pos.le).trans h.budget

include h in
theorem change (hD : D.Stochastic) (hP : D.positive)
    (hδ : D.stepMod * √δ ≤ τ/4)
    (hx : simplex x) (hy : simplex y) (hx' : simplex x') (hy' : simplex y')
    (he : changeSize q q' x y x' y' ≤ δ) :
    D.passage q' x' y' - D.passage q x y ≤ η := by
  obtain ⟨m,hm,hr⟩ := h.near _ _ hx hy
  have ht := h.budget' hm
  unfold changeSize at he
  have h₁ := tv_nonneg x x'
  have h₂ := tv_nonneg y y'
  have h₃ := abs_nonneg (q-q')
  have hq := hr.quota hD hP (by linarith : |q-q'| ≤ δ) hδ
  have hs := hq.source hD hP hx' (by linarith : tv x x' ≤ δ) hδ
  have hd := hs.destination hD hP hy' (by linarith : tv y y' ≤ δ) hδ
  linarith [hd.cost hD hP,h.small,h.pos]

end Compression
end Competing.Arm
