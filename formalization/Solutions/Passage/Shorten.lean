module
public import Solutions.Passage.Descent

/-! A bounded rank decreases on every sufficiently accurate step outside
the marked sets. At a marked source retain the step out of its last
occurrence. The finite bound counts marks, expensive steps and rank. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Real
open scoped Classical
namespace Competing.Arm
variable {d k : ℕ} {D : Arm d} {q τ ε r B u : ℝ} {x y : V d} {n : ℕ} {a : ℝ}

structure Guard (D : Arm d) (q : ℝ) (k : ℕ) (r B u : ℝ) where
  site : Fin k → V d
  rank : V d → ℝ
  radius : 0 < r
  limit : 0 ≤ B
  step : 0 < u
  range : ∀ x, simplex x → rank x ∈ Set.Icc 0 B
  falls : ∀ x y, simplex x → simplex y → (∀ i, r ≤ tv x (site i)) →
    tv y (D.fluid q x) ≤ u → rank y + 1 ≤ rank x

namespace Guard
variable (g : D.Guard q k r B u) {s : Finset (Fin k)}

def allow (s : Finset (Fin k)) (x : V d) : Prop := ∀ i, tv x (g.site i) < r → i ∈ s

def capacity (s : Finset (Fin k)) (x : V d) (a : ℝ) :=
  1 + g.rank x + (B+1)*(s.card + a/u^2)

theorem capacity_pos (s : Finset (Fin k)) (hx : simplex x) (ha : 0 ≤ a) :
    0 < g.capacity s x a := by
  have h := (g.range x hx).1
  have hb := g.limit
  unfold capacity
  positivity

theorem capacity_erase {z : V d} {b : ℝ} (hx : simplex x) (hz : simplex z)
    (hb : b ≤ a) {i : Fin k} (hi : i ∈ s) :
    g.capacity (s.erase i) z b + 1 ≤ g.capacity s x a := by
  have hc : ((s.erase i).card : ℝ) + 1 = s.card := by exact_mod_cast card_erase_add_one hi
  have he : ((s.erase i).card : ℝ) + b/u^2 + 1 ≤ s.card + a/u^2 := by
    linarith [div_le_div_of_nonneg_right hb (sq_nonneg u)]
  unfold capacity
  linarith [mul_le_mul_of_nonneg_left he (by linarith [g.limit] : 0 ≤ B+1),
    (g.range z hz).2,(g.range x hx).1]

theorem capacity_outside (hD : D.Stochastic) (hP : D.positive) (ht : τ ≤ u^2)
    {z : V d} {b : ℝ} (hx : simplex x) (hz : simplex z) (hb : b ≤ a)
    (he : D.oneCost q x z + b ≤ a + τ) (h : ∀ i, r ≤ tv x (g.site i)) :
    g.capacity s z b + 1 ≤ g.capacity s x a := by
  have hp : 0 < u^2 := pow_pos g.step _
  have hn : 0 ≤ B+1 := by linarith [g.limit]
  unfold capacity
  rcases le_or_gt (tv z (D.fluid q x)) u with h₁|h₁
  · linarith [g.falls _ _ hx hz h h₁,
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hb hp.le) hn]
  · have h₂ := oneCost_pinsker hD hP q hx hz
    have h₃ : b + u^2 ≤ a := by nlinarith [g.step]
    have h₄ := div_le_div_of_nonneg_right h₃ hp.le
    rw [add_div,div_self hp.ne'] at h₄
    linarith [mul_le_mul_of_nonneg_left h₄ hn,(g.range z hz).2,(g.range x hx).1]

theorem cut (hD : D.Stochastic) (hP : D.positive) (ht : τ ≤ u^2)
    (hc : D.stepMod * √(2*r) ≤ ε) (h : D.Descent q τ (g.allow s) x y a) :
    ∃ (t : Finset (Fin k)) (z : V d) (b : ℝ), simplex z ∧
      D.oneCost q x z + b + t.card * ε ≤ a + τ + s.card * ε ∧
      ((z = y ∧ b = 0) ∨
        (D.Descent q τ (g.allow t) z y b ∧ g.capacity t z b + 1 ≤ g.capacity s x a)) := by
  have hx := h.valid.1
  by_cases hout : ∀ i, r ≤ tv x (g.site i)
  · obtain ⟨z,b,hz,_,hb,he,hl⟩ := h.first
    refine ⟨s,z,b,hz,add_le_add_left he _,hl.imp_right fun hd =>
      ⟨hd,g.capacity_outside hD hP ht hx hz hb he hout⟩⟩
  push Not at hout
  obtain ⟨i,hi⟩ := hout
  have his := h.valid.2.1 i hi
  have hf (v) (hv : g.allow s v) (h' : ¬tv v (g.site i) < r) : g.allow (s.erase i) v := by
    intro j hj
    exact mem_erase.mpr ⟨fun e => h' (e ▸ hj),hv j hj⟩
  rcases h.restrict_or_last (fun v => tv v (g.site i) < r) hf with
    h'|⟨v,z,b,hv,hv',hz,_,hb,he,hl⟩
  · exact (notMem_erase i s (h'.valid.2.1 i hi)).elim
  have hd : tv v x ≤ 2*r := by
    linarith [tv_triangle v (g.site i) x,tv_symm (g.site i) x]
  have hh := step_change_le (q := q) (q' := q) hD hP hv hz hx hz (by simpa using hd) hc
  have hcard : ((s.erase i).card:ℝ) + 1 = s.card := by exact_mod_cast card_erase_add_one his
  refine ⟨s.erase i,z,b,hz,?_,hl.imp_right fun h' =>
    ⟨h',g.capacity_erase hx hz hb his⟩⟩
  linarith [congrArg (· * ε) hcard]

theorem shorten (hD : D.Stochastic) (hP : D.positive) (ht₀ : 0 ≤ τ) (ht : τ ≤ u^2)
    (he : 0 ≤ ε) (hc : D.stepMod * √(2*r) ≤ ε) (h : D.Descent q τ (g.allow s) x y a)
    (hb : g.capacity s x a ≤ n) :
    ∃ m ≤ n, D.Route q x y m (a + n*τ + s.card*ε) := by
  induction n generalizing s x a with
  | zero => exact False.elim (by push_cast at hb; linarith [g.capacity_pos s h.valid.1 h.valid.2.2])
  | succ n ih =>
    obtain ⟨t,z,b,hz,hh,h'⟩ := g.cut hD hP ht hc h
    rcases h' with ⟨rfl,rfl⟩|⟨hs,hs'⟩
    · refine ⟨1,by omega,.one h.valid.1 hz ?_⟩
      push_cast
      linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) ht₀,
        mul_nonneg (Nat.cast_nonneg (α := ℝ) t.card) he]
    · obtain ⟨m,hm,hw⟩ := ih hs (by push_cast at hb; linarith)
      exact ⟨m+1,by omega,.cons h.valid.1 hw (by push_cast; linarith)⟩

end Guard
end Competing.Arm
