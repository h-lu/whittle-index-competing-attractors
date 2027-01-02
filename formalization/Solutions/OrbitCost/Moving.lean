module
public import Solutions.OrbitCost.Bill

/-! The only moving D cuts on the locked pattern are in the input
intervals and in the flat immediately below each suppressed tape
interval. This identifies their exact price coefficients. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Competing.Memory
open scoped Classical
namespace Competing.Calendar
variable {n : ℕ} {i : Fin n} {s : ℝ} {w δ : ℚ} {P : Layout n}

theorem Layout.Room.below (h : P.Room w δ) (hx : |s-level i| ≤ (P.segment w:ℝ))
    (hs : s ≤ (P.board w δ).start i) :
    (P.board w δ).In (nextFlat i) s := by
  let B := P.board w δ
  refine ⟨?_,by rw [Board.following];exact hs⟩
  by_cases he : i.val+1 < n
  · let j : Fin n := ⟨i.val+1,he⟩
    have hj : i < j := by rw [Fin.lt_def];exact Nat.lt_succ_self _
    have h1 : nextFlat i = flat j := by
      simp only [nextFlat,flat,j,Fin.ext_iff];omega
    have h2 : Ioc (flat j) (d0 (2*n)) = insert (gate j) (Ioc (gate j) (d0 (2*n))) := by
      ext u
      simp only [mem_Ioc,mem_insert,Fin.ext_iff,Fin.lt_def,Fin.le_def,flat,gate,d0]
      omega
    have h3 : tail B.w (flat j) = (B.start j:ℝ) + w := by
      rw [tail,h2,sum_insert (by simp)]
      change B.w (gate j) + tail B.w (gate j) = _
      rw [show tail B.w (gate j) = _ from B.tail_gate j,Board.w,B.width_gate,add_comm];rfl
    rw [h1,h3]
    exact (h.lower_full hj hx).le
  have h1 : nextFlat i = d0 (2*n) := by
    simp only [nextFlat,d0,Fin.ext_iff];omega
  rw [h1,tail,Ioc_self,sum_empty]
  linarith [(h.position hx).1]

namespace Circuit.Setting
variable {X : Type} [Fintype X] {C : Circuit X} {on : X → Bool} {β : ℝ}
  {t : ℕ} {j : Fin C.n}
variable (h : C.Setting on) (hp : C.layout.Room w δ)
  (hq : β ∈ Set.Icc 0 ((δ:ℝ)/20))
include h hp hq

theorem input_in (hi : C.group j = C.inp) (he : t ≡ slot j.succ [MOD period C.n]) :
    (C.layout.board w δ).In (gate j) (C.schedule on w δ β t) := by
  have hh := ratio hp hq
  have hr := abs_le.mp hh
  rw [Board.gate_in,h.own hp hq j he,hi,h.input]
  have hd : (C.layout.board w δ).lam = w := rfl
  rw [hd]
  constructor <;> linarith [mul_le_mul_of_nonneg_left hr.1 hp.real.le,
    mul_le_mul_of_nonneg_left hr.2 hp.real.le,hp.real]

theorem tape_in (hi : C.group j = C.tape) (he : t ≡ slot j.succ [MOD period C.n]) :
    (C.layout.board w δ).In (nextFlat j) (C.schedule on w δ β t) := by
  have hn := h.unchanged h.valid.reader (ratio hp hq)
  rw [h.off,ite_eq_right (by decide)] at hn
  refine hp.below ((h.pattern hp hq).near he) ?_
  rw [h.own hp hq j he,hi]
  exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos hp.real.le (by linarith))

theorem change (he : t ≡ slot j.succ [MOD period C.n]) :
    let B := C.layout.board w δ
    B.charge (C.schedule on w δ β t) - B.charge (C.schedule on w δ 0 t) =
      (if C.group j = C.tape then (upper (nextFlat j):ℝ)*β else 0) -
      (if C.group j = C.inp then (upper (gate j):ℝ)*β else 0) := by
  have h0 : (0:ℝ) ∈ Set.Icc 0 ((δ:ℝ)/20) := ⟨le_rfl,by linarith [hp.lower]⟩
  have hv := (h.pattern hp hq).okay
  dsimp only
  by_cases hi : C.group j = C.inp
  · have ht : C.group j ≠ C.tape := hi.trans_ne h.valid.reader.symm
    rw [hv.affine (gate_lt j).le (h.input_in hp h0 hi he) (h.input_in hp hq hi he),
      h.moves hp hq j he,ite_eq_left hi,ite_eq_right ht,ite_eq_left hi];ring
  by_cases ht : C.group j = C.tape
  · rw [hv.affine (next_le j) (h.tape_in hp h0 ht he) (h.tape_in hp hq ht he),
      h.moves hp hq j he]
    simp [ht,h.valid.reader]
  rw [h.moves hp hq j he];simp [hi,ht]

end Circuit.Setting
end Competing.Calendar
