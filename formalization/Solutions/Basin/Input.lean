module
public import Solutions.Basin.Strict

/-! Every passive reading is on a slot. At the input slots the
sum is identically zero by routing and the zero incoming column. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Competing.Memory
namespace Competing.Calendar
variable {n : ℕ} {w δ ε : ℚ} {q : ℝ} {t r : ℕ} {B : Board n} {θ : Trim n}

def measureAt (B : Board n) (ε : ℚ) (θ : Trim n) (v : Values n) (q : ℝ)
    (x : Space n) (t : ℕ) :=
  let A := B.apparatus ε θ
  A.y q (((A.arm v).real.fluid q)^[t] x)

theorem Board.Built.scalar_mean (h : B.Built ε θ) {x} (hx : simplex x) (v : Values n)
    (q : ℝ) (ht : memory n+3 ≤ t) :
    let A := B.apparatus ε θ
    let y := measureAt B ε θ v q x
    y t = (A.offset (B.table.make ε θ).excess:ℝ) - A.β q +
        ((∑ k : Step n, A.φ k (read (-y (back t k)))) + B.passive y t) := by
  have he := h.legal.whittle h.balanced ht hx v q
  dsimp only [Hardware.delayed] at he
  rw [sum_add_distrib,(h.valid.actual h.slow h.trim).2] at he
  exact he

namespace Circuit
variable {X : Type} [Fintype X] {C : Circuit X} {on : X → Bool} {β : ℝ}
  {y : ℕ → ℝ} {i : Fin C.n}

theorem Aligned.slot {s t : ℕ} (h : C.Aligned on w δ β t (y s)) {j}
    (hj : (C.layout.board w δ).z j (y s) ≠ 0) :
    ∃ k : Fin C.n, t ≡ Calendar.slot k.succ [MOD period C.n] := by
  by_cases hi : C.openInput t j
  · exact ⟨_,hi.2⟩
  exact mask_source ((h.fixed j hi).symm.trans_ne hj)

theorem Valid.input_zero (h : C.Valid) (hv : (C.layout.board w δ).Valid)
    (ht : span C.n ≤ t) (hi : C.openInput (r+t) i)
    (hy : ∀ s < t, C.Aligned on w δ β (r+s) (y s)) :
    (C.layout.board w δ).passive y t = 0 := by
  have hs : Sources i.succ ((C.layout.board w δ).gates y) t := by
    intro k j hj
    obtain ⟨_,hl,he⟩ := back_bounds t k ht
    obtain ⟨l,hh⟩ := (hy _ hl).slot hj
    refine ⟨l,shrink ?_⟩
    refine (hh.symm.add_right (ticks k)).trans ?_
    rw [Nat.add_assoc,he];exact hi.2
  rw [Board.passive_eq,hv.receive hs,Board.received,sum_eq_zero,mul_zero]
  intro j _
  refine sum_eq_zero fun d _ => ?_
  change (C.matrix j (i.succ,d):ℝ)*_ = _
  rw [C.direct,h.no_input _ _ _ hi.1,Rat.cast_zero,zero_mul]

variable {θ : Trim C.n} {x u : Space C.n} {v : Values C.n}
theorem Valid.input_equal (h : C.Valid) (hb : (C.layout.board w δ).Built ε θ)
    (hx : simplex x) (hu : simplex u) (ht : memory C.n+3 ≤ t) (hi : C.openInput (r+t) i)
    (ha : ∀ s < t, C.Aligned on w δ β (r+s) (measureAt (C.layout.board w δ) ε θ v q x s))
    (hd : ∀ s < t, C.Aligned on w δ β (r+s) (measureAt (C.layout.board w δ) ε θ v q u s)) :
    measureAt (C.layout.board w δ) ε θ v q x t = measureAt (C.layout.board w δ) ε θ v q u t := by
  have hs : span C.n ≤ t := by rw [span_eq];omega
  rw [hb.scalar_mean hx v q ht,hb.scalar_mean hu v q ht,
    h.input_zero hb.valid hs hi ha,h.input_zero hb.valid hs hi hd]
  refine congrArg (_ + ·) (congrArg (· + (0:ℝ)) (sum_congr rfl fun k _ => ?_))
  have hh := (back_bounds t k hs).2.1
  rw [(ha _ hh).active,(hd _ hh).active]

end Circuit
end Competing.Calendar
