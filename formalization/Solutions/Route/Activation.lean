module
public import Solutions.Route.Sum

/-! The two marker histories determine each slot baseline, with
the opposite-marker contribution between zero and η. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset
namespace Competing.Calendar
variable {n t r : ℕ} {B : Board n} {i : Fin n} {v y : ℕ → ℝ}

def average (n r : ℕ) (v : ℕ → ℝ) (t : ℕ) :=
  (∑ k : Step n, if residue k = r then v (back t k) else 0) / 2000

theorem avg_eq {x : ℝ} (hp : 0 < r) (hr : r < period n)
    (he : ∀ k : Step n, residue k = r → v (back t k) = x) :
    average n r v t = x := by
  rw [average,← sum_filter,sum_congr rfl (g := fun _ => x) (fun k hk =>
    he k (mem_filter.mp hk).2),sum_const,nsmul_eq_mul,residue_count n r hr hp]
  push_cast;ring

theorem avg_bounds {x y : ℝ} (hp : 0 < r) (hr : r < period n)
    (he : ∀ k : Step n, residue k = r → v (back t k) ∈ Set.Icc x y) :
    average n r v t ∈ Set.Icc x y := by
  have hl := sum_le_sum (s := univ.filter fun k : Step n => residue k = r) fun k hk =>
    (he k (mem_filter.mp hk).2).1
  have hu := sum_le_sum (s := univ.filter fun k : Step n => residue k = r) fun k hk =>
    (he k (mem_filter.mp hk).2).2
  rw [sum_const,nsmul_eq_mul,residue_count n r hr hp] at hl hu
  push_cast at hl hu
  rw [average,← sum_filter];constructor <;> linarith

def heat (i : Fin n) (v : ℕ → ℝ) (t) := average n (slot i.succ) (g₁ ∘ v) t
def external (i : Fin n) (v : ℕ → ℝ) (t) := average n (slot i.succ) (g₂ ∘ v) t
def faint (i : Fin n) (v : ℕ → ℝ) (t) := average n (half n + slot i.succ) (read ∘ v) t

theorem period_lt (i : Label n) : slot i < period n :=
  (slot_lt i).trans_le (by unfold period;omega)

theorem faint_unit (i : Fin n) (v t) : faint i v t ∈ Set.Icc (0:ℝ) 1 :=
  avg_bounds (by have := half_pos n;omega)
    (by unfold period;have := slot_lt i.succ;omega) (fun _ _ => read_le _)

theorem heat_full (hv : ∀ k : Step n, residue k = slot i.succ → 1/5 ≤ v (back t k)) :
    heat i v t = 1 := avg_eq (slot_pos i) (period_lt _) fun k hk => plateau _ (hv k hk)

theorem zero_off (B : Board n) (k : Step n) : B.damp k 0 = 0 := by
  norm_num [Board.damp,Board.φ,Memory.clip]

theorem Active.marker (B : Board n) (h : Active (0 : Label n) v t) :
    B.loss v t = 0 := by
  refine sum_eq_zero fun k _ => ?_
  by_cases hz : v (back t k) = 0
  · rw [hz,zero_off]
  have hh := h k hz
  rw [slot_zero] at hh
  rcases residue_pair (half_pos _) hh with he|he
  · rw [B.damp_zero he]
  rw [add_zero] at he
  rw [B.damp_positive (by rw [he];exact half_pos _),B.c_opposite he]

theorem Active.no_sample (h : Active i.succ v t) : mean n v t = 0 := by
  rw [mean,sum_eq_zero,zero_div]
  intro k hk
  by_contra hz
  have hh := h k hz
  rw [show residue k = 0 from Nat.mod_eq_zero_of_dvd (sampled hk)] at hh
  exact (slot_pos i).ne (hh.eq_of_lt_of_lt (half_pos _) (slot_lt _))

theorem Active.slot_loss (B : Board n) (h : Active i.succ v t) :
    B.loss v t = (B.level i:ℝ) * heat i v t +
      (if B.ext i then 12*B.lam else 0 : ℚ)*external i v t + B.η * faint i v t := by
  let F (k : Step n) := if residue k = slot i.succ then g₁ (v (back t k)) else 0
  let E (k : Step n) := if residue k = slot i.succ then g₂ (v (back t k)) else 0
  let G (k : Step n) := if residue k = half n+slot i.succ then read (v (back t k)) else 0
  have he (k : Step n) : B.damp k (v (back t k)) =
      ((B.level i:ℝ) * F k + (if B.ext i then 12*B.lam else 0 : ℚ)*E k + B.η*G k)/2000 := by
    have hp := slot_pos i
    have hx := half_pos n
    by_cases h1 : residue k = slot i.succ
    · rw [B.damp_positive (by omega),B.c_direct h1]
      simp [F,E,G,h1,hx.ne']
    by_cases h2 : residue k = half n + slot i.succ
    · rw [B.damp_positive (by omega),B.c_weak h2]
      simp [F,E,G,h2,hx.ne']
    have hz : v (back t k) = 0 := of_not_not fun hn =>
      (residue_pair (slot_lt _) (h k hn)).elim h1 h2
    simp only [F,E,G,ite_eq_right h1,ite_eq_right h2,mul_zero,hz,zero_off,add_zero,zero_div]
  simp only [Board.loss,he,← sum_div,sum_add_distrib,← mul_sum]
  change _ = _ * ((∑ k, F k)/2000) + _ * ((∑ k, E k)/2000) + _ * ((∑ k, G k)/2000)
  ring

end Competing.Calendar
