module
public import Solutions.Window.Weak

/-! Exact silence and alignment, including the controller-by-controller
claim at every positive activation. The margin is uniform in the
history and the budget. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset
namespace Competing.Calendar
variable {n t u r a b s m j : ℕ} {c β κ τ : ℝ}
  {B : Board n} {v y : ℕ → ℝ}

def after (n m j : ℕ) := margin n m + danger n j

namespace Track
variable (h : Track B v y a b c β κ) (f : Stable B κ τ m)
  (safe : B.Safe) (g : Narrow B κ j)
include h f safe g

theorem silence (ht : a + after n m j ≤ t) (hb : t ≤ b) (hb' : u ≤ b)
    (hl : u ≤ t + 4*span n) (hr : t ≤ u + 4*span n)
    (hv : 2/100 ≤ v u) (hd : ¬t ≡ u [MOD half n]) : v t = 0 := by
  let i := t - j * blockLen n
  have hw := span_pos n
  have hh : after n m j = margin n m + (j*blockLen n + 10*span n) := rfl
  have ha : a + margin n m + 1 ≤ i := by unfold i;omega
  refine le_antisymm (extinct (n := n) (a := i) (by linarith [h.valid.eta.1]) g.length
    (by unfold i;omega) (fun s h1 h2 => (h.levels s (by omega) (by omega)).2) ?_)
    (h.levels t (by omega) hb).1
  intro s h1 h2 hm hp
  obtain ⟨r,hr',hr'',he,hv'⟩ := h.preceding_large f safe g (s := s)
    (by omega) hb' hv (by omega) (by omega) (by unfold danger;unfold i at h1;omega) (by omega)
  exact h.decay f safe g (by omega) (by omega) hp hr' hr'' hv' (fun hs =>
    hd (((shrink hm).symm.trans hs).trans (shrink he)))

theorem aligned (ht : a + after n m j ≤ t) (hb : t ≤ b) (hv : 0 < v t)
    {k : Step n} (hy : 81/10 ≤ y (back t k)) :
    ∃ (i : Fin n) (u : ℕ), reaches n (back t k) u (slot i.succ) ∧
      t ≡ u [MOD half n] ∧ 14/100 < v u := by
  have hm : a + settle n m + 4*span n ≤ t := by unfold after margin at ht;omega
  have hk := back_bounds t k (by omega)
  obtain ⟨l,i,hl,hu⟩ := h.high f (by omega) (by omega) hy
  have h1 := back_bounds (back t k) l (by omega)
  have hr := reached (k := l) (by omega : span n ≤ back t k)
  rw [hl] at hr
  refine ⟨i,_,hr,?_,hu⟩
  exact of_not_not fun he => hv.ne' (h.silence f safe g ht hb (by omega)
    (by omega) (by omega) (by linarith) he)

theorem sender (ht : a + after n m j ≤ t) (hb : t ≤ b) (hv : 0 < v t)
    {k : Step n} (hy : 81/10 ≤ y (back t k)) {l : Fin n} (hn : B.W.slope l k ≠ 0) :
    ∃ d, k = wire l (0,d) ∧ B.W.slope l k = B.W l (0,d) := by
  obtain ⟨i,u,hr,hu,_⟩ := h.aligned f safe g ht hb hv hy
  have hh : slot i.succ + ticks k ≡ slot (0 : Label n) [MOD half n] :=
    Nat.ModEq.rfl.add_left_cancel (a := u) (by
      rw [slot_zero,add_zero]
      exact (shrink (anchored (by unfold after margin at ht;omega) hr)).symm.trans hu)
  obtain ⟨rfl,hv⟩ := deliver h.valid.wire hn hh
  exact hv

theorem empty (ht : a + after n m j ≤ t) (hb : t ≤ b) (hb' : u ≤ b)
    (hl : u ≤ t + 2*span n) (hr : t ≤ u + 2*span n) (hv : 2/100 ≤ v u) :
    ∀ k : Step n, ¬back t k ≡ u [MOD half n] →
      a + after n m j ≤ back t k → v (back t k) = 0 := by
  intro k he h1
  have hh := back_bounds t k (by unfold after margin at ht;omega)
  exact h.silence f safe g h1 (by omega) hb' (by omega) (by omega) hv he

end Track
end Competing.Calendar
