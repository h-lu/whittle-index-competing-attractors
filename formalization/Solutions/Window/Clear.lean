module
public import Solutions.Window.Positive

/-! A negative drift for each positive sample with a small preceding
maximum. The smaller activation cap keeps all samples in this regime. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset
namespace Competing.Calendar
variable {n t u a b s m j : ℕ} {c β κ τ : ℝ} {B : Board n} {v y : ℕ → ℝ}

def Ordinary (B : Board n) (β : ℝ) (v y : ℕ → ℝ) (t : ℕ) :=
  |y t - (B.base v β t + B.passive y t)| ≤ (B.δ:ℝ)/40

namespace Track
variable (h : Track B v y a b c β κ) (f : Stable B κ τ m)
include h f

theorem descent (safe : B.Safe) (ht : a + margin n m ≤ t)
    (hb : t ≤ b) (hv : 0 < v t) (he : Ordinary B β v y t)
    (hm : mean n v t ≤ 4/10) :
    v t + (B.δ:ℝ)/10 ≤ mean n v t := by
  have ha : a + span n ≤ t := by unfold margin at ht;omega
  have hd := (abs_le.mp he).1
  unfold Board.base at hd
  linarith [h.active (by omega) hb hv,h.passive_nonneg f safe ht hb hv,
    h.damp ha hb,(abs_le.mp h.quota).2,mul_le_mul_of_nonneg_left hm h.valid.delta.1.le,h.valid.delta.1]

theorem gone (safe : B.Safe) (ht : a + margin n m ≤ s)
    (hj : 1 < (j:ℝ) * ((B.δ:ℝ)/10)) (hs : s + j*blockLen n ≤ t)
    (hb : t ≤ b)
    (he : ∀ x, s ≤ x → x ≤ t → x ≡ t [MOD period n] →
      Ordinary B β v y x ∧ mean n v x ≤ 4/10) : v t = 0 := by
  have hh : a + span n ≤ s := by unfold margin at ht;omega
  apply le_antisymm _ (h.levels _ (by omega) hb).1
  refine extinct (n := n) (a := s) (by linarith [h.valid.delta.1]) hj hs
    (fun x h1 h2 => (h.levels _ (by omega) (by omega)).2) ?_
  intro x h1 h2 h3 hx
  obtain ⟨r,hr,hv⟩ := mean_max (by omega : span n ≤ x) v
  obtain ⟨h4,h5⟩ := he x h1 h2 h3
  exact ⟨r,hr,(h.descent f safe (by omega) (by omega) hx h4 h5).trans hv⟩

theorem off (hs : a + span n ≤ t) (hb : t ≤ b)
    (hz : ∀ u, t-span n ≤ u → u < t → v u = 0) : y t ≤ 8 := by
  have hh : B.loss v t = 0 := by
    apply sum_eq_zero
    intro k _
    have ht := back_bounds t k (by omega)
    have he := h.valid.damp_bounds k (h.history hs hb k)
    exact le_antisymm (he.2.trans_eq (hz _ ht.1 ht.2.1)) he.1
  linarith [(abs_le.mp (h.sandwich hs hb)).2,(h.means hs hb).1,h.err,h.error_small f]

theorem under : -(11/10) ≤ (B.δ:ℝ) - β - (1+2*(B.δ:ℝ)) - star n * (B.lam:ℝ) := by
  have he := h.error_small f
  unfold Board.error at he
  linarith [(abs_le.mp h.quota).2,h.valid.delta.1,h.err]

end Track
end Competing.Calendar
