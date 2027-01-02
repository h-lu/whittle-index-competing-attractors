module
public import Solutions.Window.Sources

/-! Route any nonzero physical slope back to its actual sending
slot, even when several intervals have been passed there. This is
also a per-bit sign result, before summation over controllers. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset
namespace Competing.Calendar
variable {n t u a b s m : ℕ} {j : Label n} {i l : Fin n} {W : Network n}
  {k : Step n} {c β κ τ : ℝ} {B : Board n} {v y : ℕ → ℝ}

structure Board.Safe (B : Board n) : Prop where
  bottom : 81/10 ≤ B.height (Fin.last n)
  marker : ∀ i d, 0 ≤ B.W i (0,d)
  cross : ∀ i j, 0 ≤ B.W i (j,true)

theorem anchored (ht : span n ≤ t) (hr : reaches n (back t k) u (slot i.succ)) :
    t ≡ u + (slot i.succ + ticks k) [MOD period n] := by
  rw [← add_assoc]
  exact (show t ≡ back t k + ticks k [MOD period n] by rw [(back_bounds t k ht).2.2]).trans
    (Nat.ModEq.add_right _ hr)

theorem deliver (h : Network.Valid W) (hn : W.slope l k ≠ 0)
    (hs : slot i.succ + ticks k ≡ slot j [MOD half n]) :
    l = i ∧ ∃ d, k = wire i (j,d) ∧ W.slope l k = W i (j,d) := by
  rcases h.support _ _ hn with hp|⟨p,hp,hk,_⟩
  · obtain ⟨z,_,rfl⟩ := mem_image.mp hp
    rw [extra_ticks] at hs
    exact ((spare_blank z).excludes _ _ hs).elim
  subst k
  simp only [wire,edge_ticks] at hs
  obtain ⟨hi,hj⟩ := separated hp hs
  have := Fin.succ_injective _ hi
  subst l
  exact ⟨rfl,p.2,by rw [← hj],by rw [← hj];exact W.value hp⟩

theorem exact_route (h : Network.Valid W) (hn : W.slope l k ≠ 0)
    (ht : span n ≤ t) (hr : reaches n (back t k) u (slot i.succ))
    {d : Bool} (he : reaches n t u (lift n d + slot j)) :
    l = i ∧ k = wire i (j,d) ∧ W.slope l k = W i (j,d) := by
  have hm := Nat.ModEq.rfl.add_left_cancel ((anchored ht hr).symm.trans he)
  have hh : lift n d ≡ 0 [MOD half n] := by cases d <;> simp [lift,Nat.ModEq]
  have hs := (shrink hm).trans (hh.add_right _)
  rw [zero_add] at hs
  obtain ⟨hl,z,hz,hv⟩ := deliver h hn hs
  rw [hz,wire,edge_ticks,shift,add_assoc] at hm
  have ha : period n + (lift n z + slot j) ≡ lift n z + slot j [MOD period n] := by
    simp [Nat.ModEq]
  have hd : lift n z ≡ lift n d [MOD period n] := Nat.ModEq.rfl.add_right_cancel (ha.symm.trans hm)
  rw [lift_eq (hd.eq_of_lt_of_lt (lift_lt ..) (lift_lt ..))] at hz hv
  exact ⟨hl,hz,hv⟩

namespace Board
variable (h : B.Valid) (hs : B.Safe)
include h hs

theorem aligned_marker (ht : span n ≤ t) (hr : reaches n (back t k) u (slot i.succ))
    (he : t ≡ u [MOD half n]) :
    0 ≤ B.W.slope l k := by
  by_contra! hn
  have hh : slot i.succ + ticks k ≡ slot (0 : Label n) [MOD half n] :=
    Nat.ModEq.rfl.add_left_cancel (a := u) (by
      rw [slot_zero,add_zero];exact (shrink (anchored ht hr)).symm.trans he)
  obtain ⟨_,d,_,hv⟩ := deliver h.wire hn.ne hh
  exact hn.not_ge (hv.symm ▸ hs.marker i d)

theorem aligned_weak (ht : span n ≤ t) (hr : reaches n (back t k) u (slot i.succ))
    (he : weak n t u) :
    0 ≤ B.W.slope l k := by
  by_contra! hn
  obtain ⟨j,hj⟩ := he
  have hv := (exact_route h.wire hn.ne ht hr (d := true) (j := j.succ) hj).2.2
  exact hn.not_ge (hv.symm ▸ hs.cross i j.succ)

theorem bottom_bound (i) : 81/10 ≤ (B.start i:ℝ) := by
  have ht : (81:ℝ)/10 ≤ B.w (Memory.d0 (2*n)) := by
    rw [w,B.width₀];simpa using (Rat.cast_le (K := ℝ)).mpr hs.bottom
  rw [← show Memory.tail B.w (gate i) = B.start i from B.tail_gate _]
  exact ht.trans (single_le_sum (f := B.w)
    (fun j _ => Rat.cast_nonneg.mpr (h.widths j).le) (mem_Ioc.mpr ⟨gate_lt i,le_rfl⟩))

theorem negative {z} (hn : B.ψ k z < 0) : 81/10 ≤ z ∧ ∃ l, B.W.slope l k < 0 := by
  constructor
  · by_contra! hl
    have hz (i) : B.z i z = 0 := read_zero
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hl.le.trans (bottom_bound h hs i))) h.lam.le)
    simp [ψ,hz] at hn
  by_contra! hl
  exact hn.not_ge (sum_nonneg fun i _ => mul_nonneg
    (mul_nonneg h.lam.le (read_le _).1) (Rat.cast_nonneg.mpr (hl i)))

end Board
end Competing.Calendar
