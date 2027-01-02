module
public import Solutions.Kick.Loss

/-! Preserve single-marker support. Before the regular estimates
take over, use the lower bound for previous primary samples. Later
the sign and source estimates apply directly. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset
namespace Competing.Calendar.Kick
variable {n t m : ℕ} {v y : ℕ → ℝ} {B : Board n} {τ : ℝ}

def Point (n : ℕ) (v y : ℕ → ℝ) (t : ℕ) :=
  (v t ≠ 0 → t ≡ 0 [MOD period n]) ∧
  (81/10 ≤ y t → ∃ i : Fin n, t ≡ slot i.succ [MOD period n])

namespace Trial
variable (h : Trial B v y)
include h

theorem cold (hv : 0 < y t) (hu : y t ≤ 7) : Point n v y t :=
  ⟨fun hn => (hn (by rw [h.reading,read_zero (by linarith)])).elim,fun ht => by linarith⟩

theorem formula (ht : date n < t) :
    y t = (B.δ:ℝ) + B.loss v t - (1+2*(B.δ:ℝ))*mean n v t +
      B.passive y t + bonus B t := by
  conv_lhs => rw [B.recovers v y 0 t]
  rw [h.delayed t ht,Board.base,sub_zero]

theorem early (hd : star n * (B.lam:ℝ) ≤ 1/20) (ht : date n < t)
    (hp : Single n v y t) (hw : Warm n v t) : Point n v y t := by
  have hs := (before n).trans ht.le
  have hr := abs_le.mp (small h.valid ht)
  have hh := abs_le.mp ((h.track t).budget t)
  have he := h.formula ht
  have h1 := h.valid.delta.1
  have h2 := h.valid.delta.2
  by_cases hz : t ≡ 0 [MOD period n]
  · have hz' : t ≡ slot (0 : Label n) [MOD half n] := by rw [slot_zero];exact shrink hz
    rw [(hp.impulse hs hz').1.marker] at he
    have hu := mean_unit (v := v) hs (fun _ _ => h.unit _)
    exact ⟨fun _ => hz,fun hy => by linarith [hu.1,mul_nonneg h1.le hu.1]⟩
  rw [hp.zero_mean hs hz,mul_zero,sub_zero] at he
  have hm := (Nat.mod_modEq t (period n)).symm
  rcases mode_cases n (t%period n) with hl|hl|⟨i,hi⟩|⟨i,hi⟩|ho
  · exact (hz (by rw [← hl];exact hm)).elim
  · have hx : t ≡ half n + slot (0 : Label n) [MOD period n] := by
      rw [slot_zero,add_zero,← hl];exact hm
    have hx' := (shrink hx).trans (shifted 0 true)
    rw [(hp.impulse hs hx').1.marker] at he
    have h3 := nonneg B ht hx'
    have h4 := hp.cross_pos h.valid h.safe hs hx
    exact h.cold (by linarith) (by linarith)
  · have hx : t ≡ slot i.succ [MOD period n] := by rw [← hi];exact hm
    have hv : 0 < y t := by linarith [hp.main_loss hs h.valid hx hw]
    exact ⟨fun hn => (hn (by rw [h.reading,read_zero (by linarith)])).elim,fun _ => ⟨_,hx⟩⟩
  · have hx : t ≡ half n + slot i.succ [MOD period n] := by rw [← hi];exact hm
    have h3 := nonneg B ht ((shrink hx).trans (shifted i.succ true))
    have h4 := hp.cross_pos h.valid h.safe hs hx
    exact h.cold (by linarith [h.valid.loss_nonneg (t := t) (v := v) (fun k => h.unit _)])
      (by linarith [hp.weak_loss hs h.valid hx,h.valid.eta.2])
  obtain ⟨hl,hu⟩ := hp.blank_loss hs h hm (Nat.mod_lt _ (length_pos _)) ho hw
  exact h.cold (by linarith) (by linarith)

theorem regular (f : Stable B 0 τ m) (ht : date n + 1 + margin n m ≤ t)
    (hp : Single n v y t) : Point n v y t := by
  have hh := h.track t
  have hs : span n ≤ t := by unfold margin at ht;omega
  constructor
  · intro hv
    have hu := (h.unit t).1.lt_of_ne hv.symm
    have he := hh.positive f h.safe ht le_rfl hu
    by_contra hn
    rw [hp.zero_mean hs hn] at he
    linarith [h.valid.delta.1,hh.damp (by unfold margin at ht;omega) le_rfl]
  intro hy
  obtain ⟨k,i,hk,hv⟩ := hh.high f (by unfold margin at ht;omega) le_rfl hy
  have he := hp.marker _ (back_bounds t k hs).2.1 (by linarith)
  have hl := reached (k := k) hs
  unfold reaches at hl
  rw [hk] at hl
  exact ⟨i,by simpa using hl.trans (he.add_right _)⟩

end Trial
end Competing.Calendar.Kick
