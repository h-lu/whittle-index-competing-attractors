module
public import Solutions.Escape.Difference

/-! The sum of all exclusion averages is the original sum. A signal
supported on a single logical register therefore has its exact
intended gain in the total over the physical copies. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset
open scoped Classical
namespace Competing.Calendar.Circuit
variable {X : Type} [Fintype X] {C : Circuit X} {g : X}
  {u z : Fin C.n → ℝ}

theorem sum_feed (hg : g ≠ C.fire) (u : Fin C.n → ℝ) :
    ∑ i ∈ C.pool g, C.feed u g i = ∑ i ∈ C.pool g, u i := by
  have hn : (101:ℝ) ≤ C.number g := by exact_mod_cast Valid.more hg
  apply mul_left_cancel₀ (by linarith : (C.number g:ℝ)-1 ≠ 0)
  rw [mul_sum]
  have h₁ (i) (hi : i ∈ C.pool g) :
      ((C.number g:ℝ)-1)*C.feed u g i = (C.number g:ℝ)*C.avg u g - u i := by
    have he := C.mem_pool.mp hi
    have h := Valid.exclusion u (he.trans_ne hg)
    dsimp only at h
    rwa [he] at h
  rw [sum_congr rfl h₁,sum_sub_distrib,sum_const,nsmul_eq_mul,C.pool_size,
    avg,mul_div_cancel₀ _ (by linarith : (C.number g:ℝ) ≠ 0)]
  ring

def confined (C : Circuit X) (g : X) (u z : Fin C.n → ℝ) :=
  ∀ i, C.group i ≠ g → u i = z i

theorem confined.signal_diff (h : C.confined g u z) (i : Fin C.n) :
    C.send u i false - C.send z i false =
      C.coef g (C.group i) false * (C.feed u g i - C.feed z g i) := by
  rw [C.signal,C.signal,weighted,weighted,← sum_sub_distrib,sum_eq_single g]
  · ring
  · intro b _ hb
    have he : C.feed u b i = C.feed z b i := by
      unfold feed
      rw [sum_congr rfl (show ∀ j ∈ C.senders b i, u j = z j from
        fun j hj => h j ((C.eligible.mp hj).2.trans_ne hb))]
    rw [he,sub_self]
  simp

def diffTotal (C : Circuit X) (g : X) (u z : Fin C.n → ℝ) :=
  ∑ i ∈ C.pool g, (u i-z i)

theorem confined.total (h : C.confined g u z) (hg : g ≠ C.fire) :
    ∑ i ∈ C.pool g, (C.send u i false - C.send z i false) =
      C.coef g g false * C.diffTotal g u z := by
  have he (i) (hi : i ∈ C.pool g) :
      C.send u i false - C.send z i false =
        C.coef g g false * (C.feed u g i - C.feed z g i) := by
    rw [h.signal_diff,C.mem_pool.mp hi]
  rw [sum_congr rfl he,← mul_sum,sum_sub_distrib,sum_feed hg,sum_feed hg,diffTotal,sum_sub_distrib]

theorem bounded_growth {f : ℕ → ℝ} {b d : ℝ} (hd : 2 ≤ d) (h : ∀ k, f k ≤ b) (h₁ : 0 < f 1)
    (hs : ∀ j, d*f j ≤ f (j+1)) : False := by
  have hl (j : ℕ) : ((j:ℝ)+1)*f 1 ≤ f (j+1) := by
    induction j with
    | zero => simp
    | succ j ih =>
      push_cast
      have he := mul_nonneg (Nat.cast_nonneg (α := ℝ) j) h₁.le
      have hp : 0 ≤ f (j+1) := by linarith only [ih,he,h₁]
      linarith only [ih,hs (j+1),he,mul_le_mul_of_nonneg_right hd hp]
  obtain ⟨j,hj⟩ := exists_nat_gt (b / f 1)
  linarith [(div_lt_iff₀ h₁).mp hj,hl j,h (j+1)]

end Competing.Calendar.Circuit
