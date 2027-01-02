module
public import Solutions.Window.Clear

/-! Apply the finite estimates to the rank-swapped mean dynamics.
All laws used here are the actual marginal laws of the word arm. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Competing.Memory
namespace Competing.Calendar
variable {n t u a b m : ℕ} {β τ : ℝ} {B : Board n} {v y : ℕ → ℝ}

abbrev Values (n : ℕ) := QVec (size (2*n) (memory n))
abbrev Space (n : ℕ) := V (size (2*n) (memory n))
abbrev Trim (n : ℕ) := Pos n → Birth.Tilt (memory n)
abbrev SetUp (n : ℕ) := Tuning (2*n) (memory n)

namespace Board
variable {ε : ℚ} {θ : Trim n} {q : ℝ}

structure Built (B : Board n) (ε : ℚ) (θ : Trim n) : Prop where
  valid : B.Valid
  safe : B.Safe
  slow : Memory.Table.Slow (memory n) ε
  trim : B.table.perturb θ

def swap (B : Board n) (ε : ℚ) (θ : Trim n) (w : Values n) :=
  ((B.apparatus ε θ).arm w).real.rankedMean (alternative (2*n) (memory n))

theorem excess_eq {m p : ℕ} (S : Memory.Table m p) (ε θ) : (S.make ε θ).excess = S.excess ε := rfl

namespace Built
variable (h : B.Built ε θ)
include h

theorem legal : (B.apparatus ε θ).Legal := (h.valid.fits.admissible h.slow h.trim).legal

theorem balanced : (B.apparatus ε θ).Balanced (B.table.make ε θ).excess :=
  (h.valid.fits.admissible h.slow h.trim).balanced

theorem offset : (B.apparatus ε θ).offset (B.table.make ε θ).excess = B.δ :=
  by rw [excess_eq];exact h.valid.fits.offset h.slow _

theorem delayed (hv : ∀ k : Step n, v (back t k) ∈ Set.Icc (0:ℝ) 1) (y : ℕ → ℝ) (q) :
    let A := B.apparatus ε θ
    (A.offset (B.table.make ε θ).excess:ℝ) - A.β q + A.delayed v y t =
      B.base v (A.β q) t + B.passive y t := by
  obtain ⟨hc,hd⟩ := h.valid.actual h.slow h.trim
  dsimp only
  rw [h.offset,Hardware.delayed,hc,hd,sum_add_distrib]
  change _ - _ + ((∑ k, B.φ k (v (back t k))) + B.passive y t) = _
  rw [B.split_sum hv,base]
  ring

theorem quota (hq : 1/2 ≤ q ∧ q ≤ 1/2 + (ε:ℝ)*B.δ/20) :
    |(B.apparatus ε θ).β q| ≤ (B.δ:ℝ)/20 := by
  have he := Rat.cast_pos (K := ℝ) |>.mpr h.slow.pos
  change |(q-1/2)/(ε:ℝ)| ≤ _
  rw [abs_div,abs_of_pos he,abs_of_nonneg (sub_nonneg.mpr hq.1),div_le_iff₀ he]
  linarith [hq.2]

theorem swapped (f : Stable B 0 τ m) {x : Space n} (hx : simplex x)
    (hq : |(B.apparatus ε θ).β q| ≤ (B.δ:ℝ)/20) (w : Values n) (b : ℕ) :
    let A := B.apparatus ε θ
    let p := fun t => (B.swap ε θ w q)^[t] x
    Track B (A.vAlt q ∘ p) (A.y q ∘ p) (memory n+3) b (1/5) (A.β q) 0 := by
  let A := B.apparatus ε θ
  let p := fun t => (B.swap ε θ w q)^[t] x
  let v := A.vAlt q ∘ p
  let y := A.y q ∘ p
  obtain ⟨hv,hcap,hstep⟩ := h.legal.alternative_delay h.balanced hx w q
  have hu : ∀ s, v s ∈ Set.Icc (0:ℝ) 1 := hv
  have he (s) (hs : memory n+3 ≤ s) :
      y s = B.base v (A.β q) s + B.passive y s :=
    (hstep s hs).trans (h.delayed (fun k => hu (back s k)) y q)
  refine ⟨h.valid,by norm_num,hq,le_rfl,fun s _ _ => hu s,?_,?_⟩
  · intro s hs _
    refine ⟨1/5,by norm_num,hcap s (by omega) ?_⟩
    change -(11/10) ≤ y s
    rw [he s hs,base]
    have ht : span n ≤ s := by rw [span_eq];omega
    have hl := h.valid.loss_nonneg (t := s) (v := v) (fun k => hu _)
    have hm := mean_unit (v := v) ht fun u _ => hu _
    have hd : -(star n * (B.lam:ℝ)) ≤ B.passive y s :=
      (abs_le.mp (h.valid.messages_sum fun k => y (back s k))).1
    have hf := f.fine.small
    have hτ : τ ≤ 1/1000000000000 := by
      have hz : 0 ≤ (star n:ℝ) := Rat.cast_nonneg.mpr (star_nonneg n)
      have hh : 0 < B.error 0 := by
        unfold error;linarith [h.valid.delta.1,mul_nonneg hz h.valid.lam.le]
      have ht' := (le_mul_of_one_le_left f.fine.positive.le
        (by exact_mod_cast span_pos n : (1:ℝ) ≤ span n)).trans (le_add_of_nonneg_left hh.le)
      exact ht'.trans ((le_mul_of_one_le_left (f.fine.positive.le.trans ht') (by simp)).trans f.tiny)
    unfold error at hf
    change |A.β q| ≤ _ at hq
    linarith [h.valid.delta.1,(abs_le.mp hq).2,mul_le_of_le_one_right
      (by linarith [h.valid.delta.1] : 0 ≤ 1+2*(B.δ:ℝ)) hm.2]
  intro s hs _
  change |y s - (B.base v (A.β q) s + B.passive y s)| ≤ 0
  rw [he s (by omega),sub_self,abs_zero]

end Built
end Board
end Competing.Calendar
