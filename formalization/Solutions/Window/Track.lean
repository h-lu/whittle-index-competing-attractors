module
public import Solutions.Window.Inhibit

/-! A finite stretch of the delayed equations. The error bound here
is a bound on each absolute error, so one may use twice κ. The scalar
capacity can vary by date. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Competing.Memory
namespace Competing.Calendar
variable {n a b s t u : ℕ} {c β κ : ℝ} {B : Board n} {v y : ℕ → ℝ}

def Board.error (B : Board n) (κ : ℝ) :=
  4*(B.δ:ℝ) + star n * (B.lam:ℝ) + 2*κ

def Board.base (B : Board n) (v : ℕ → ℝ) (β : ℝ) (t : ℕ) :=
  (B.δ:ℝ) - β + B.loss v t - (1+2*(B.δ:ℝ))*mean n v t

structure Track (B : Board n) (v y : ℕ → ℝ) (a b : ℕ) (c β κ : ℝ) : Prop where
  valid : B.Valid
  cap : c ∈ Set.Icc (1/5:ℝ) 1
  quota : |β| ≤ (B.δ:ℝ)/20
  err : 0 ≤ κ
  levels : ∀ s, a ≤ s → s ≤ b → v s ∈ Set.Icc (0:ℝ) 1
  clipped : ∀ s, a ≤ s → s ≤ b →
    ∃ w, |w-c| ≤ κ ∧ v s = clip w (-y s)
  delay : ∀ s, a + span n ≤ s → s ≤ b →
    |y s - (B.base v β s + B.passive y s)| ≤ κ

namespace Track
variable (h : Track B v y a b c β κ)
include h

theorem nonneg : 0 < B.error κ := by
  have he := mul_nonneg (Rat.cast_nonneg (K := ℝ) |>.mpr (star_nonneg n)) h.valid.lam.le
  unfold Board.error
  linarith [h.valid.delta.1,h.err]

theorem history (ht : a + span n ≤ t) (hb : t ≤ b) (k : Step n) :
    v (back t k) ∈ Set.Icc (0:ℝ) 1 := by
  have := back_bounds t k (by omega)
  exact h.levels _ (by omega) (by omega)

theorem means (ht : a + span n ≤ t) (hb : t ≤ b) : mean n v t ∈ Set.Icc (0:ℝ) 1 := by
  apply mean_unit (by omega)
  intro s hs
  obtain ⟨k,hk,rfl⟩ := parent_step hs
  exact h.history ht hb k

theorem damp (ht : a + span n ≤ t) (hb : t ≤ b) : 0 ≤ B.loss v t :=
  h.valid.loss_nonneg (h.history ht hb)

theorem budget (t : ℕ) : |B.passive y t| ≤ (star n:ℝ)*B.lam :=
  h.valid.messages_sum (fun k => y (back t k))

theorem active (ht : a ≤ t) (hb : t ≤ b) (hv : 0 < v t) : v t ≤ -y t := by
  obtain ⟨w,_,hw⟩ := h.clipped t ht hb
  rw [hw,clip] at hv ⊢
  have hh := lt_of_lt_of_le hv (min_le_right w _)
  rw [max_eq_left (((lt_max_iff.mp hh).resolve_right (lt_irrefl _)).le)]
  exact min_le_right ..

theorem limit (ht : a ≤ t) (hb : t ≤ b) : v t ≤ c + κ := by
  obtain ⟨w,hw,hv⟩ := h.clipped t ht hb
  rw [hv]
  exact (min_le_left ..).trans (by linarith [(abs_le.mp hw).2])

theorem sandwich (ht : a + span n ≤ t) (hb : t ≤ b) :
    |y t + mean n v t - B.loss v t| ≤ B.error κ - κ := by
  have hd := abs_le.mp (h.delay t ht hb)
  have hp := abs_le.mp (h.budget t)
  have hq := abs_le.mp h.quota
  have hm := h.means ht hb
  have h1 := h.valid.delta.1
  unfold Board.base at hd
  unfold Board.error
  rw [abs_le]
  constructor <;> linarith [mul_nonneg h1.le hm.1,mul_le_of_le_one_right h1.le hm.2]

theorem upper (ht : a + span n ≤ t) (hb : t ≤ b) (hv : 0 < v t) :
    v t + B.loss v t ≤ mean n v t + B.error κ := by
  linarith [h.active (by omega) hb hv,(abs_le.mp (h.sandwich ht hb)).1,h.err]

theorem parent (ht : a + span n ≤ t) (hb : t ≤ b) (hv : 0 < v t) :
    ∃ u, Parent n t u ∧ v t ≤ v u + B.error κ := by
  obtain ⟨u,hu,he⟩ := mean_max (by omega : span n ≤ t) v
  exact ⟨u,hu,by linarith [h.upper ht hb hv,h.damp ht hb]⟩

theorem close_mean (ht : a + span n ≤ t) (hb : t ≤ b) :
    |v t - mean n v t| ≤ B.error κ + B.loss v t := by
  have hs := abs_le.mp (h.sandwich ht hb)
  have hh := h.damp ht hb
  obtain ⟨w,hw,hv⟩ := h.clipped t (by omega) hb
  have hm : mean n v t ≤ c + κ :=
    mean_le (by omega) fun s h' => h.limit (by have := h'.near';omega) (h'.lt.le.trans hb)
  have he := h.nonneg
  have hd : 2*κ ≤ B.error κ := by
    have hp := h.valid.lam
    have hz : 0 ≤ (star n : ℝ) := Rat.cast_nonneg.mpr (star_nonneg n)
    unfold Board.error; linarith [h.valid.delta.1,mul_nonneg hz hp.le]
  rw [abs_sub_le_iff]
  constructor
  · by_cases hp : 0 < v t
    · linarith [h.upper ht hb hp]
    linarith [(h.means ht hb).1]
  rw [hv,sub_le_iff_le_add',clip,min_add]
  exact le_min (by linarith [(abs_le.mp hw).1])
    (by linarith [le_max_left (-y t) (0:ℝ),h.err])

end Track
end Competing.Calendar
