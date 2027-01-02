module
public import Solutions.Locked.Period

/-! In the prescribed range of readings, high memory is active,
and the only low memory state that can be active is the first one.
Its active mass is computed at the actual cutoff. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset
namespace Competing.Memory
variable {m p : ℕ} {x : V (size m p)} {q : ℝ} {A : Hardware m p}

theorem price_sum (f : State (size m p) → ℝ)
    (hl : ∀ i, i < place m p 0 → f i = 0) (hr : ∀ i, low m p < i → f i = 0) :
    ∑ i, f i = (∑ i, f (place m p i)) + f (low m p) := by
  have hu : (∑ i, f (place m p i)) =
      ∑ i, (f i - if i = low m p then f (low m p) else 0) := by
    refine Fintype.sum_of_injective _ (place_inj m p) _ _ ?_ ?_
    · intro i hi
      split
      next he => rw [he,sub_self]
      next he =>
        rw [sub_zero]
        rcases lt_or_ge i (place m p 0) with h|h
        · exact hl _ h
        by_cases hu : low m p < i
        · exact hr _ hu
        have hh : i ≤ place m p (c2 m) := by
          change i ≤ C₂ m p
          have := (neighbors m p).2.2
          simp only [Fin.le_def,Fin.lt_def,Fin.ext_iff] at *
          omega
        obtain ⟨j,hj⟩ := ctrl_of_between h hh
        exact (hi ⟨j,hj.symm⟩).elim
    intro i
    have he : place m p i ≠ low m p := (memory_below le_rfl i).symm
    rw [ite_eq_right he,sub_zero]
  rw [hu,sum_sub_distrib,sum_ite_eq',ite_eq_left (mem_univ _),sub_add_cancel]

namespace Hardware.Legal
variable (h : A.Legal)
include h

theorem high_cut (hp : A.Preset x) :
    scan m p x - before x (place m p 0) = 12 * A.ε := by
  have ht := h.total
  rw [sum_blocks,h.one,h.two] at ht
  have hc : ∑ i ∈ Iic (d0 m), A.width i = 12 := by linarith
  have hh : Iic (d0 m) = insert 0 (Ioc 0 (d0 m)) := by
    ext i
    simp only [mem_Iic,mem_insert,mem_Ioc,Fin.ext_iff,Fin.le_def,Fin.lt_def,Fin.val_zero];omega
  have he : ∑ i ∈ Iic (d0 m), x (place m p i) = (A.ε:ℝ)*12 := by
    simp only [hp _,← mul_sum,← Rat.cast_sum,hc,Rat.cast_ofNat]
  rw [hh,sum_insert (by simp),← through_diff x (Fin.zero_le _),Competing.through_eq x (place m p 0)] at he
  change x (place m p 0) + (scan m p x - _) = _ at he
  linarith

theorem low_cut (hp : A.Preset x) :
    before x (low m p) = scan m p x + (A.ε:ℝ) := by
  obtain ⟨h1,h2,h3⟩ := neighbors m p
  rw [before_adj x h3,Competing.through_eq,before_adj x h2,Competing.through_eq,before_adj x h1]
  change scan m p x + x (place m p (c1 m)) + x (place m p (c2 m)) = _
  rw [hp,hp,h.one,h.two];push_cast;ring

theorem filled (hx : Competing.simplex x) (hp : A.Preset x) (hy : A.y q x ≤ 12)
    {i} (hi : i < place m p 0) : Arm.allocation q x i = x i := by
  apply Arm.full_of_le
  exact (hx.through_le hi).trans (by
    linarith [h.high_cut hp,h.cutoff q (x := x),mul_le_mul_of_nonneg_left hy h.eps_real.le])

theorem low_through (hp : A.Preset x) (hy : -3 ≤ A.y q x)
    (hl : 2*(A.ε:ℝ) ≤ x (low m p)) : q ≤ through x (low m p) := by
  rw [Competing.through_eq,h.low_cut hp]
  linarith [h.cutoff q (x := x),mul_le_mul_of_nonneg_left hy h.eps_real.le]

theorem empty (hx : Competing.simplex x) (hp : A.Preset x) (hy : -3 ≤ A.y q x)
    (hl : 2*(A.ε:ℝ) ≤ x (low m p)) {i} (hi : low m p < i) :
    Arm.allocation q x i = 0 :=
  Arm.empty_of_le hx ((h.low_through hp hy hl).trans (hx.through_le hi))

theorem first_low (hx : Competing.simplex x) (hp : A.Preset x) (hy : -3 ≤ A.y q x)
    (hl : 2*(A.ε:ℝ) ≤ x (low m p)) :
    Arm.allocation q x (low m p) = A.ε * max (-A.y q x-1) 0 := by
  have ht := h.low_through hp hy hl
  rw [Competing.through_eq] at ht
  change min _ (max (q-before x (low m p)) 0) = _
  rw [min_eq_right (max_le (by linarith) (hx.1 _)),h.low_cut hp,
    mul_max_of_nonneg _ _ h.eps_real.le,mul_zero,mul_sub,mul_neg,h.cutoff]
  congr 1
  ring

end Hardware.Legal
end Competing.Memory
