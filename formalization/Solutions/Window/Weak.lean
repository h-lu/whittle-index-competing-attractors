module
public import Solutions.Window.Landing

/-! A small but strictly positive influence reaches every weakly
inhibited slot. The backward bound at a positive activation uses
only the small bias and innovation terms. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset
namespace Competing.Calendar
variable {n t u r a b s m j : ℕ} {c β κ τ : ℝ}
  {B : Board n} {v y : ℕ → ℝ}

def danger (n j : ℕ) := j * blockLen n + 10*span n

structure Narrow (B : Board n) (κ : ℝ) (j : ℕ) : Prop where
  length : 1 < (j:ℝ)*((B.η:ℝ)/1000000)
  bias : 2*(B.δ:ℝ)+κ ≤ (B.η:ℝ)/1000000
  error : (2*(B.δ:ℝ)+κ) * (danger n j:ℝ) < 1/1000

theorem Board.Valid.weak_loss (h : B.Valid) (ht : span n ≤ t)
    (hv : ∀ k : Step n, v (back t k) ∈ Set.Icc (0:ℝ) 1)
    (hu : t-span n ≤ u) (hlt : u < t) (hs : weak n t u) :
    B.η * v u / 2000 ≤ B.loss v t := by
  obtain ⟨k,rfl⟩ := window_step ht hu hlt
  refine le_trans ?_ (single_le_sum (f := fun k => B.damp k (v (back t k)))
    (fun k _ => (h.damp_bounds _ (hv k)).1) (mem_univ k))
  obtain ⟨i,hi⟩ := hs
  have he : reaches n t (back t k) (half n+slot i.succ) := hi
  have hk := he.res (by unfold period;have := slot_lt i.succ;omega) ht
    (k := k) Nat.ModEq.rfl
  rw [B.damp_positive (by rw [hk];have := half_pos n;omega),B.c_weak hk,read_of_mem (hv k)]

namespace Track
variable (h : Track B v y a b c β κ) (f : Stable B κ τ m) (safe : B.Safe)
include h f safe

theorem back_bound (ht : a + margin n m ≤ t)
    (hb : t ≤ b) (hv : 0 < v t) :
    v t + B.loss v t ≤ mean n v t + (2*(B.δ:ℝ) + κ) := by
  have ha : a + span n ≤ t := by unfold margin at ht;omega
  linarith [h.positive f safe ht hb hv,(abs_le.mp h.quota).2,h.valid.delta.1,
    mul_le_of_le_one_right h.valid.delta.1.le (h.means ha hb).2]

theorem trace (ht : a + margin n m ≤ t)
    (hb : t ≤ b) (hv : 0 < v t) :
    ∃ u, Parent n t u ∧ v t ≤ v u + (2*(B.δ:ℝ) + κ) := by
  have ha : a + span n ≤ t := by unfold margin at ht;omega
  obtain ⟨u,hu,he⟩ := mean_max (by omega : span n ≤ t) v
  exact ⟨u,hu,by linarith [h.back_bound f safe ht hb hv,h.damp ha hb]⟩

theorem preceding_large (g : Narrow B κ j)
    (hu : a + margin n m ≤ u) (hb : u ≤ b) (hv : 2/100 ≤ v u)
    (hs : a + margin n m + 1 ≤ s) (hb' : s ≤ b)
    (ht : u + 1 ≤ s + danger n j) (hz : s ≤ u + 4*span n) :
    ∃ r, s-span n ≤ r ∧ r < s ∧ r ≡ u [MOD period n] ∧ 1/100 ≤ v r := by
  rcases lt_or_ge u s with hl|hl
  · obtain ⟨r,h1,h2,h3⟩ := preceding (by unfold margin at hs;omega : span n ≤ s) u
    have hc := h.nearby f (r := u) (by unfold margin at hu;omega) hb
      (by linarith [h.threshold f]) (by omega) (by omega) (by omega) h3
    exact ⟨r,h1,h2,h3,by linarith [(abs_le.mp hc).1]⟩
  have hd : 0 ≤ 2*(B.δ:ℝ)+κ := by linarith [h.valid.delta.1,h.err]
  have he : (2*(B.δ:ℝ)+κ)*((u-(s-1):ℕ):ℝ) < 1/1000 :=
    (mul_le_mul_of_nonneg_left (by exact_mod_cast (show u-(s-1) ≤ danger n j by omega)) hd).trans_lt g.error
  obtain ⟨r,h1,h2,h3,h4⟩ := ancestor (v := v) (t := u) (a := s-1) (by omega) hd
    (by linarith) (n := n) (fun z hz hz' _ => h.trace f safe (by omega) (by omega))
  exact ⟨r,by rw [twice];have := block_pos n;omega,by omega,h3,by linarith⟩

theorem decay (g : Narrow B κ j)
    (ht : a + margin n m ≤ t) (hb : t ≤ b) (hv : 0 < v t)
    (hu : t-span n ≤ u) (hl : u < t) (hh : 1/100 ≤ v u)
    (hd : ¬t ≡ u [MOD half n]) :
    ∃ r, Parent n t r ∧ v t + (B.η:ℝ)/1000000 ≤ v r := by
  have ha : a + span n ≤ t := by unfold margin at ht;omega
  obtain ⟨r,hr,he⟩ := mean_max (by omega : span n ≤ t) v
  have hp := h.back_bound f safe ht hb hv
  refine ⟨r,hr,?_⟩
  by_cases hw : weak n t u
  · have hi := h.valid.weak_loss (by omega) (h.history ha hb) hu hl hw
    linarith [mul_le_mul_of_nonneg_left hh h.valid.eta.1.le,g.bias,h.valid.eta.1]
  have hi := h.valid.strong_loss (by omega) (h.history ha hb) hu hl ⟨hd,hw⟩
  linarith [g.bias,h.valid.eta.2]

end Track
end Competing.Calendar
