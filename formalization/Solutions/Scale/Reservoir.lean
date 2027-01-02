module
public import Solutions.Scale.Repeat

/-! Exponents of the window terms, with the fixed word length allowed to be arbitrarily large. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Function
open scoped Classical
namespace Competing

open Filter Topology Real
namespace Scale
variable {c d e r s : ℝ} {f g : ℕ → ℝ} {N : ℕ}

open Background Noise Memory Calendar
variable {m n p : ℕ} {η δ κ : ℝ} {P : Plan (2*n) (memory n)} {T : ℕ → ℕ}

theorem polynomial (m p : ℕ) : Upper (loss m p) 0 := by
  have he := (Upper.size.add (Upper.const (c := 1) zero_le_one)).pow ((m+3)*(p+2))
  rw [mul_zero] at he
  exact (Upper.const (show 0 ≤ (m:ℝ)+3 by positivity)).add he

theorem reset (P : Plan m p) (η : ℝ) :
    Upper (fun N => errorBound P N η) (-(rate p η * (P.ε:ℝ))) := by
  have he := (Upper.const (show (0:ℝ) ≤ 2 by norm_num)).mul (Upper.exp (-(rate p η * (P.ε:ℝ))))
  rwa [zero_add] at he

theorem background (P : Plan (2*n) (memory n)) (η : ℝ)
    (ht : Upper (fun N => (T N:ℝ)) c) :
    Upper (fun N => Island.failure P η N (T N)) (c-(rate (memory n) η * (P.ε:ℝ))) := by
  have he := ht.mul ((polynomial (2*n) (memory n)).mul (reset P η))
  rw [zero_add,← sub_eq_add_neg] at he
  exact he

theorem coins (P : Plan m p) (c : ℝ) :
    Upper (fun N => 2*fade P c N) (-c*(P.ε:ℝ)^2) := by
  have he := (Upper.const (show (0:ℝ) ≤ 2 by norm_num)).mul (Upper.exp (-c*(P.ε:ℝ)^2))
  unfold E at he
  simpa only [fade,mul_assoc,zero_add] using he

theorem small_coins {P : Plan m p} (hp : 0 < P.ε) (hr : 0 < r) :
    ∀ᶠ N in atTop, 2*fade P (r^2/4) N ≤ 1/2 :=
  ((coins P (r^2/4)).null (mul_neg_of_neg_of_pos
    (neg_neg_of_pos (by positivity)) (by have := Rat.cast_pos (K := ℝ) |>.mpr hp;positivity))).eventually
    (ge_mem_nhds (by norm_num))

theorem request (P : Plan m p) (r : ℝ) (j : ℕ) :
    Lower (fun N => cost P N r j) (-(j:ℝ)*(64*r^2)*P.ε^2) := by
  have he := ((Lower.const (show (0:ℝ) < 1/4 by norm_num)).mul
    (Lower.exp (-(64*r^2)*(P.ε:ℝ)^2))).pow j
  simpa only [cost,fade,E,zero_add,mul_assoc,neg_mul,mul_neg] using he

theorem trial (P : Plan m p) (r : ℝ) (j : ℕ) (hc : (j:ℝ)*r^2*64 ≤ c) :
    Lower (fun N => cost P N r j) (-c*P.ε^2) :=
  (request P r j).small (by
    convert mul_le_mul_of_nonneg_right (neg_le_neg hc) (sq_nonneg (P.ε:ℝ)) using 1
    ring)

end Scale
end Competing
