module
public import Solutions.Escape.Path

/-! Exact path properties used in the terminal-orbit tests. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Competing.Memory Function
namespace Competing.Calendar
variable {n t s r j : ℕ} {P : Layout n} {w δ ε : ℚ} {θ : Trim n} {v : Values n} {q : ℝ}

namespace Scene
variable {R : Scene P w δ ε θ v q} {x : Space n} {y : ℕ → ℝ} {k : ℕ} {e r₀ : ℝ}

def amount (y : ℕ → ℝ) (t) := read (-y t)

def Shifted (R : Scene P w δ ε θ v q) (x : Space n) (k : ℕ) (r₀ e : ℝ) (y : ℕ → ℝ) : Prop :=
  x ∈ R.S ∧ 0 < e ∧ e < r₀ ∧ e ≤ 2*(R.error:ℝ) ∧ (∀ t, |y t-R.Y x t| < r₀) ∧
    (∀ t < k, y t = R.Y x t) ∧
    ∀ t, memory n+3 ≤ t →
      y t = R.B.base (amount y) R.β t + R.B.passive y t + if t = k then e else 0

theorem shake (hx : x ∈ R.S) (hf : R.D.finiteChain q) (ht : R.D.Terminal q x)
    (hk : 0 < k) (hr : 0 < r₀) :
    ∃ e y, R.Shifted x k r₀ e y := by
  have h := R.built.legal
  have hs := (ht.iter (h.stochastic v) (h.pos v) k).stable hf (h.stochastic v) (h.pos v)
  have hp := lt_min hr (Rat.cast_pos (K := ℝ) |>.mpr R.tuned.error)
  obtain ⟨e,⟨he,he'⟩,hv,hv'⟩ := h.close (R.comp.valid hx) hk hs hp
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp he'
  let Z := R.A.displace v q x k e
  let y := R.A.y q ∘ Z
  refine ⟨e,y,hx,he,h₁,by linarith,fun t => (hv' t).trans_le (min_le_left ..),?_,?_⟩
  · intro t h₀
    unfold y Z
    rw [comp_apply,Hardware.displace]
    rw [ite_eq_left h₀];rfl
  intro t h₀
  have hh := h.impulse_delay (v := v) (q := q) (X := Z)
    (e := fun s => if s = k then e else 0) R.built.balanced h₀ hv
    (fun s => Hardware.displaced v q k e s)
  have hd := R.built.delayed (v := amount y) (t := t) (fun _ => read_le _) y q
  exact hh.trans (congrArg (· + (if t = k then e else 0)) hd)

namespace Shifted
variable (h : R.Shifted x k r₀ e y)
include h

theorem source : x ∈ R.S := h.1
theorem positive : 0 < e := h.2.1
theorem bound : e < r₀ := h.2.2.1
theorem small : e ≤ 2*(R.error:ℝ) := h.2.2.2.1
theorem close (t) : |y t-R.Y x t| < r₀ := h.2.2.2.2.1 t
theorem prior (ht : t < k) : y t = R.Y x t := h.2.2.2.2.2.1 t ht
theorem delayed (ht : memory n+3 ≤ t) :
    y t = R.B.base (amount y) R.β t + R.B.passive y t + if t = k then e else 0 :=
  h.2.2.2.2.2.2 t ht

theorem track (b) : Track R.B (amount y) y (memory n+3) b 1 R.β e := by
  refine ⟨R.built.valid,by norm_num,R.built.quota R.band,h.positive.le,fun _ _ _ => read_le _,
    fun _ _ _ => ⟨1,by rw [sub_self,abs_zero];exact h.positive.le,rfl⟩,?_⟩
  intro s hs _
  rw [h.delayed (by omega),add_sub_cancel_left]
  split
  · rw [abs_of_pos h.positive]
  rw [abs_zero];exact h.positive.le

theorem activation (t) : |amount y t-R.V x t| < r₀ :=
  (read_lip _ _).trans_lt (by rw [neg_sub_neg,abs_sub_comm];exact h.close t)

theorem ceiling (ht : steady n ≤ t) (hv : 0 < amount y t) :
    amount y t + (if t = k then e else 0) ≤
      (1+2*(δ:ℝ))*mean n (amount y) t - ((δ:ℝ)-R.β) := by
  have hb := (h.track t).passive_nonneg (R.tuned.near e h.small) R.built.safe ht le_rfl hv
  have h₁ : memory n+3+span n ≤ t := by unfold steady margin at ht;omega
  have h₂ := (h.track t).active (by omega) le_rfl hv
  have h₃ := h.delayed (t := t) (by omega)
  change y t = (δ:ℝ)-R.β+R.B.loss (amount y) t - (1+2*(δ:ℝ))*mean n (amount y) t +
    R.B.passive y t + _ at h₃
  linarith only [hb,h₂,h₃,(h.track t).damp h₁ le_rfl]

end Shifted
end Scene
end Competing.Calendar
