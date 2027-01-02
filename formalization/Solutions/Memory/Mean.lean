module
public import Solutions.Memory.Center

/-! Exact centering, controller proportions and one-bit responses at
each lag, using the same reference action on every quota. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset
open scoped Classical
namespace Competing.Memory.Hardware
open Node Mass
variable {m p : ℕ} (A : Hardware m p)

def offset (b : Age p → ℚ) := -1/2 + ∑ k, A.ρ^(k.val+1)*b k

theorem through_eq : through A.π (D₀ m p) = (A.station readTest : ℝ) := by
  rw [through]
  simp only [π_apply,← Rat.cast_sum,πQ,partial_sum]
  refine congrArg (fun f => (A.station f : ℝ)) ?_
  ext x
  simp [mem_Iic,← above_iff,readTest]

theorem slope_read (i k) : A.effect i k readTest = A.slope i k := rfl

namespace Legal
variable {A} {b : Age p → ℚ} (h : A.Legal)
include h

theorem trace_centered (hb : A.Balanced b) :
    A.trace centered (p+2) = A.ε * A.offset b := by
  rw [trace,sum_range_succ',← Fin.sum_univ_eq_sum_range]
  have hv (k : Age p) :
      A.ρ^(k.val+1) * A.reset (A.roll (k.val+1) centered) = A.ε * (A.ρ^(k.val+1) * b k) := by
    rw [h.reset_roll hb];ring
  simp only [hv,← mul_sum,pow_zero,one_mul,roll,Function.iterate_zero_apply,h.reset_centered]
  unfold offset
  ring

theorem center (hb : A.Balanced b) :
    A.station readTest = 1/2 + A.ε * A.offset b := by
  have hv := h.last_reset centered
  rw [coin_zero,mul_zero,zero_add,h.trace_centered hb] at hv
  have hd : (centered : Node m p → ℚ) = readTest - fun _ => 1/2 := rfl
  rw [hd,map_sub,prob_const h.station_prob] at hv
  exact (sub_eq_iff_eq_add'.mp hv)

theorem center_real (hb : A.Balanced b) :
    through A.π (D₀ m p) = 1/2 + (A.ε:ℝ) * A.offset b := by
  rw [A.through_eq,h.center hb];push_cast;rfl

theorem ctrl_real (i) : A.π (num (ctrl i)) = (A.ε:ℝ) * A.width i := by
  rw [π_apply,h.ctrl_pi,Rat.cast_mul]

theorem through_first :
    through A.π (C₁ m p) = through A.π (D₀ m p) + (A.ε:ℝ) / 5 := by
  rw [Competing.through_eq,before_adj _ (neighbors m p).1,C₁,h.ctrl_real,h.one]
  push_cast;ring

theorem before_neutral :
    before A.π (D₀ m p) = through A.π (D₀ m p) - (A.ε:ℝ) * A.width (d0 m) := by
  rw [Competing.through_eq,D₀,h.ctrl_real];ring

theorem effect_read (i) (k : Age p) :
    A.effect i 0 (A.iterate k.val readTest) = A.slope i k := by
  have he (a) : A.word i a 0 (A.iterate k.val readTest) =
      A.ρ^k.val * A.word i a k readTest + A.trace readTest k.val := by
    rw [h.expand,map_add,map_smul,prob_const (h.word_prob ..),A.roll_word];rfl
  rw [← A.slope_read,effect_apply,effect_apply,he,he,Fin.val_zero,pow_one,pow_succ]
  ring

end Legal
end Competing.Memory.Hardware
