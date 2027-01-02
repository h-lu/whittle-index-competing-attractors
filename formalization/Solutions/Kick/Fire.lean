module
public import Solutions.Kick.Alarm

/-! All gates saturate during the forced periods. The alarm and
output continue to saturate until the first low primary sample. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset
namespace Competing.Calendar.Kick
variable {n t : ℕ}

def High (n : ℕ) (v : ℕ → ℝ) := ∀ t, t ≡ 0 [MOD period n] → 35/100 < v t

theorem ordinary_back (ht : edge n < t) {z : Label n} (he : t ≡ slot z [MOD period n])
    (j : Fin n) :
    let s := back t (wire j (z,false))
    date n < s ∧ s < t ∧ s ≡ slot j.succ [MOD period n] := by
  unfold edge at ht
  let k := wire j (z,false)
  obtain ⟨hl,hu,hb⟩ := back_bounds t k (by omega)
  have hv : slot j.succ + ticks k ≡ slot z [MOD period n] := by
    simpa [lift] using wire_shift j z false
  exact ⟨by change date n < back t k;omega,hu,
    Nat.ModEq.rfl.add_right_cancel (by rw [hb];exact he.trans hv.symm)⟩

variable {X : Type} [Fintype X] {C : Circuit X} {w κ δ : ℚ}
    {v y : ℕ → ℝ} {a : X} {i : Fin C.n}

namespace Trial
variable (h : Trial (C.layout.board w δ) v y) (hw : Tuned C.layout w κ δ)
    (hc : C.Valid) (hh : High C.n v)
include h hw

theorem force (hp : Single C.n v y t) (ht : date C.n < t) (hu : t ≤ edge C.n)
    (he : t ≡ slot i.succ [MOD period C.n]) (hf : heat i v t = 1) :
    (C.layout.board w δ).z i (y t) = 1 := by
  let B := C.layout.board w δ
  have hs := (before _).trans ht.le
  have hb := (hp.impulse hs (shrink he)).1
  have hu' := h.formula ht
  rw [hb.slot_loss,hf,mul_one,hb.no_sample,mul_zero,sub_zero,extra _ ht hu (shrink he)] at hu'
  have hx : 0 ≤ external i v t := (avg_bounds (v := g₂ ∘ v) (t := t) (slot_pos i)
    (period_lt _) (fun _ _ => read_le _)).1
  have h₁ : (0:ℚ) ≤ if B.ext i then 12*B.lam else 0 := by
    split
    · exact mul_nonneg (by norm_num) h.valid.small.width.le
    exact le_rfl
  have hd : 0 ≤ (if B.ext i then 12*B.lam else 0 : ℚ) * external i v t :=
    mul_nonneg (Rat.cast_nonneg.mpr h₁) hx
  have hη := mul_nonneg h.valid.eta.1.le (faint_unit i v t).1
  have hc : -(star C.n*(w:ℝ)) ≤ B.passive y t := (abs_le.mp ((h.track t).budget t)).1
  change y t = (δ:ℝ) + ((level i:ℝ) + (if B.ext i then 12*B.lam else 0 : ℚ) *
    external i v t + B.η*faint i v t) + B.passive y t + _ at hu'
  apply read_one
  change 1 ≤ (y t - (B.start i:ℝ))/w
  rw [le_div_iff₀ hw.room.real]
  have hl : (B.start i:ℝ)-level i + 2*w ≤ (C.layout.segment w:ℝ) :=
    (add_le_add (le_abs_self _) le_rfl).trans (hw.room.loc i)
  linarith [hw.cost,hw.room.width',hw.room.real,hw.room.lower]

include hh
omit h hw in
theorem high_heat (ht : date C.n < t) (he : t ≡ slot i.succ [MOD period C.n]) :
    heat i v t = 1 := by
  apply heat_full
  intro k hk
  linarith [hh _ (prev_marker ((before _).trans ht.le) hk he)]

variable (ha : C.Alarm a)
include ha

theorem fire (ht : date C.n < t) (he : t ≡ slot i.succ [MOD period C.n])
    (hi : C.group i = a ∨ C.group i = C.fire) : (C.layout.board w δ).z i (y t) = 1 := by
  let B := C.layout.board w δ
  induction t using Nat.strong_induction_on generalizing i with
  | ind t ih =>
    have hp := h.single ha.valid hw t
    have hf := high_heat (C := C) hh ht he
    rcases le_or_gt t (edge C.n) with hu|hu
    · exact h.force hw hp ht hu he hf
    have hn : C.group i ≠ C.inp :=
      hi.elim (fun e => e.trans_ne ha.separate) (fun e => e.trans_ne ha.valid.source.symm)
    obtain ⟨hv,hy⟩ := hp.impulse ((before _).trans ht.le) (shrink he)
    let x := takeAt (B.gates y) t i.succ false
    let z := takeAt (B.gates y) t i.succ true
    have hx (j) : x j ∈ Set.Icc (0:ℝ) 1 := read_le _
    have hz (j) : 0 ≤ z j := (read_le _).1
    have hl (j) (hj : C.group j = a) : x j = 1 := by
      obtain ⟨h1,h2,h3⟩ := ordinary_back hu he j
      exact ih _ h2 h1 h3 (Or.inl hj)
    have h₁ := ha.net (fun j => (hx j).1) hz hl hi
    have h₂ := (Circuit.average_unit hx C.inp).2
    have h₃ : 0 ≤ B.shift i v t (B.residual 0 v y t) := by
      rw [Board.shift,hf,sub_self,mul_zero,zero_add,h.delayed _ ht,late B hu,add_zero]
      exact div_nonneg (mul_nonneg h.valid.eta.1.le (faint_unit ..).1) hw.room.real.le
    have h₄ : 0 ≤ B.extInput i v t := by
      rw [Board.extInput]
      refine mul_nonneg (by split <;> norm_num) ?_
      exact (avg_bounds (v := g₂ ∘ v) (t := t) (slot_pos i) (period_lt _) (fun _ _ => read_le _)).1
    have hd := Circuit.preclip h.valid h.safe hn hv hy 0
    change B.raw i (y t) = C.net x z i + B.extInput i v t +
      B.shift i v t (B.residual 0 v y t) + 1/2 - 0/w - C.avg x C.inp at hd
    rw [zero_div] at hd
    rw [Board.gate_read]
    apply read_one
    change 1 ≤ B.raw i (y t)
    linarith

end Trial
end Competing.Calendar.Kick
