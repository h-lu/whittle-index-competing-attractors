module
public import Solutions.Empirical.Labels

/-! A changed action at each controller is counted by the actual finite-population occupation mass. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Function
open scoped Classical
namespace Competing

open Memory Memory.Node Colony
open Background
namespace Empirical
variable {m p N K t u : ℕ} {P : Plan m p}

variable {b : Budget} {η : ℝ}

variable (b) (x : Row m p b.N)

theorem fraction (j : State (size m p)) (a : Bool) :
    z b.alpha (point b x) j a =
    (#{i | num (x i) = j ∧ take b.K x i = a}:ℝ)/b.N := by
  let v : Pop (size m p) b := num ∘ x
  change z b.alpha (proportions b (counts v)) j a = _
  rw [(counts_valid v).fraction_eq,Support.fraction]
  have hh := Grouped.fiber v (move b x) (j,a)
  rw [Fintype.card_subtype,quotas] at hh
  simp only [Grouped.label,act_move,Prod.mk.injEq,v,Function.comp_apply] at hh
  rw [hh]

theorem count (j : Ctrl m) :
    usage b.alpha (point b x) j =
    (#{i | x i = ctrl j ∧ take b.K x i ≠ ref j}:ℝ)/b.N := by
  have he : usage b.alpha (point b x) j =
      z b.alpha (point b x) (Memory.place m p j) (!ref j) := by
    unfold usage opposite z
    cases ref j <;> simp
  rw [he,fraction]
  simp only [Memory.place,Equiv.apply_eq_iff_eq]
  congr 3
  ext i
  rw [mem_filter,mem_filter]
  cases ref j <;> cases take b.K x i <;> simp

theorem marker (k : Age p) (a : Bool) (v : Node m p) :
    (changeAt P k a v:ℝ) =
    ∑ j, if v = ctrl j ∧ a ≠ ref j then (P.line j k:ℝ) else 0 := by
  cases v with
  | ctrl i =>
    rw [sum_eq_single i]
    · simp only [changeAt,true_and]
      split <;> simp_all
    · intro j _ hj;simp [Ne.symm hj]
    simp
  | _ => simp [changeAt]

theorem counts (h : P.Admissible) (k : Age p) :
    delivered P k x (take b.K x)/b.N =
      P.device.reading k (usage b.alpha (point b x)) := by
  simp only [delivered,marker,Hardware.reading,count]
  rw [sum_comm,sum_div]
  refine sum_congr rfl fun j _ => ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  rw [h.line_eq]
  ring

theorem response (h : P.Admissible) (k : Age p) :
    delivered P k x (take b.K x)/Background.mass P b.N =
      P.device.responseAt k b.alpha (point b x) := by
  have he := (counts b x h k).trans (h.legal.read_usage _ (simplex x) k)
  apply mul_left_cancel₀ h.legal.eps_real.ne'
  rw [← he]
  change (P.ε:ℝ) * _ = _
  unfold Background.mass
  have := Rat.cast_pos (K := ℝ) |>.mpr h.eps
  have := b.N_real
  field_simp

end Empirical
end Competing
