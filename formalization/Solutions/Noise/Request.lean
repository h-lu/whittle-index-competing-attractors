module
public import Solutions.Noise.Separate
public import Solutions.Chance.Trials

/-! Consecutive reservoir requests on raw dates and a common cost bound for all choices of sign. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Function
open scoped Classical
namespace Competing

open Memory Memory.Node Colony
open Background Real
namespace Noise
variable {m p N K t u : ℕ} {P : Plan m p}

variable {s j T : ℕ} {v r : ℝ} {z : Film m p N}
def request (P : Plan m p) (s j : ℕ) (v r : ℝ) (z : Film m p N) :=
  ∀ t ∈ Ico s (s+j), |amount P (z t) - v| < r

theorem request.uses :
    Chance.Uses (Ico s (s+j)) (request (N := N) P s j v r) := by
  intro z w h
  apply propext
  exact forall_congr' fun u => forall_congr' fun hu => by rw [h u hu]

theorem request.at_time (h : request P s j v r z) (ht : s+1 ≤ t) (hu : t < s+1+j) :
    |Z P z t-v| < r :=
  h (t-1) (mem_Ico.mpr ⟨by omega,by omega⟩)

def cost (P : Plan m p) (N : ℕ) (r : ℝ) (j : ℕ) := (1/4 * fade P (64*r^2) N)^j

theorem cost_pos (P : Plan m p) (N r j) : 0 < cost P N r j := by unfold cost fade;positivity

theorem cost_le (P : Plan m p) (N r j) : cost P N r j ≤ 1 := by
  have hh : fade P (64*r^2) N ≤ 1 :=
    exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by exact neg_nonpos.mpr (by positivity))
      (by positivity))
  exact pow_le_one₀ (by unfold fade;positivity) (by linarith)

theorem anti (P : Plan m p) (N : ℕ) : Antitone fun c => fade P c N := by
  intro a b h
  exact exp_monotone (mul_le_mul_of_nonneg_right (neg_le_neg h) (by positivity))

variable (h : P.Admissible)
theorem obtain_request (hn : 0 < N) (ht : s+j ≤ T)
    (hr : 0 < r) (hd : r*P.ε ≤ 1/8) (hv : |v| ≤ 4*r)
    (hl : 2*fade P (r^2/4) N ≤ 1/2) :
    cost P N r j ≤ (reel h N T).pr (request P s j v r) := by
  have he : 0 < (P.ε:ℝ) := Rat.cast_pos.mpr h.eps
  have hb : |v*P.ε| ≤ 1/2 := by
    rw [abs_mul,abs_of_pos he]
    linarith [mul_le_mul_of_nonneg_right hv he.le]
  have hp := lower h hn ⟨by positivity,show r*(P.ε:ℝ) ≤ 1 by linarith⟩ hb hl
  unfold request
  rw [reel,Chance.simultaneous _ _ (Ico s (s+j)) (fun t hu =>
    mem_range.mpr ((mem_Ico.mp hu).2.trans_le ht)) (fun _ y => |amount P y-v| < r),
    prod_const,Nat.card_Ico,Nat.add_sub_cancel_left]
  unfold cost
  refine pow_le_pow_left₀ (by unfold fade;positivity)
    (le_trans (mul_le_mul_of_nonneg_left ((anti P N) ?_) (by norm_num)) hp) _
  nlinarith [(sq_le_sq.mpr (hv.trans (le_abs_self _)))]

theorem outside (hn : 0 < N) (ht : s+j ≤ T) (hd : r*P.ε ∈ Set.Icc (0:ℝ) 1) :
    (reel h N T).pr (fun z => ∃ t, s+1 ≤ t ∧ t < s+1+j ∧ r ≤ |Z P z t|) ≤
      j*(2*fade P (r^2/4) N) := by
  suffices (reel h N T).pr (fun z => ∃ t, s+1 ≤ t ∧ t < s+1+j ∧ r ≤ |Z P z t|) ≤
      ((Ico s (s+j)).card:ℝ)*(2*fade P (r^2/4) N) by simpa using this
  refine Chance.all_le _ _ (fun t z => r ≤ |Z P z (t+1)|) ?_ ?_
  · rintro z ⟨t,hh,hu,hr⟩
    exact ⟨t-1,mem_Ico.mpr ⟨by omega,by omega⟩,by rw [Nat.sub_add_cancel (by omega)];exact hr⟩
  intro t hh
  rw [on_day h ((mem_Ico.mp hh).2.trans_le ht) (fun x => r ≤ |x|)]
  exact upper h hn hd

end Noise
end Competing
