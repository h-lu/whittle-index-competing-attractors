module
public import Solutions.Copies.Network

/-! Verification of the input size, the additional marker wire
and the resulting table conditions. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset
open scoped Classical
namespace Competing.Calendar.Circuit
variable {X : Type} [Fintype X] {C : Circuit X}

theorem amount (C : Circuit X) (i) :
    C.matrix.amount i = (∑ b, |C.matrix i (0,b)|) +
      ∑ j, ∑ b, |C.edgeValue i j b| := by
  rw [Network.amount,Fintype.sum_prod_type,Fin.sum_univ_succ]
  simp only [direct]

namespace Valid
variable (h : C.Valid)
include h

theorem input_part {i j} (hi : C.group i = C.inp) (hj : C.group j ≠ C.inp) (d) :
    |C.edgeValue i j d| ≤ 2/C.abundance := by
  rw [edgeValue,ite_eq_right (show i ≠ j by intro he;exact hj (he ▸ hi))]
  rw [part,hi,C.unchanged hj,pool_size,input_count,abs_div,Nat.abs_cast]
  exact div_le_div_of_nonneg_right (h.budget ..) (by positivity)

theorem spread (i) (hi : C.layout.input i = true) : C.matrix.amount i < 99/800 := by
  have he : C.group i = C.inp := of_decide_eq_true hi
  have ht : ∑ b, |C.matrix i (0,b)| = 0 := by simp [C.marker,he,h.source]
  have hv (j) : ∑ b, |C.edgeValue i j b| ≤
      if C.group j ≠ C.inp then 4/(C.abundance:ℚ) else 0 := by
    split
    next hj =>
      have hl := sum_le_sum (s := univ) fun d _ => h.input_part he hj d
      rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_bool] at hl
      push_cast at hl;exact hl.trans_eq (by ring)
    next hj => simp [h.no_input i j _ (not_not.mp hj)]
  rw [C.amount,ht,zero_add]
  refine lt_of_le_of_lt (sum_le_sum fun j _ => hv j) ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  have hh : ((univ.filter fun j => C.group j ≠ C.inp).card:ℚ) ≤ C.supply := by
    exact_mod_cast C.remaining
  have hp : 0 < (C.abundance:ℚ) := by unfold abundance;positivity
  rw [← mul_div_assoc,div_lt_iff₀ hp,abundance]
  push_cast
  linarith [Nat.cast_nonneg (α := ℚ) C.supply]

theorem layout_valid : C.layout.Valid :=
  ⟨h.valid,h.spread,fun i d => by change 0 ≤ C.matrix i (0,d);rw [C.marker];split <;> norm_num,
    h.cross_value⟩

theorem built {w κ δ ε : ℚ} {θ : Trim C.n} (ho : C.layout.Order w κ δ)
    (he : Memory.Table.Slow (memory C.n) ε)
    (ht : (C.layout.board w δ).table.perturb θ) :
    (C.layout.board w δ).Built ε θ := ho.assemble h.layout_valid he ht

theorem family {w κ δ ε z : ℚ} {θ : Trim C.n} {U : SetUp C.n} (ho : C.layout.Order w κ δ)
    (he : Memory.Table.Slow (memory C.n) ε)
    (ht : (C.layout.board w δ).table.perturb θ)
    (hz : 0 < z) (hj : U.J.nontrivial) (hr : 0 < U.radius)
    (hs : U.radius ≤ ε*δ/2)
    (hq : ∀ q ∈ U.J.closed, 1/2 ≤ q ∧ q ≤ 1/2 + (ε:ℝ)*δ/20) :
    (C.layout.board w δ).Family ε θ (C.pool C.tape) z U :=
  ⟨h.built ho he ht,h.tape w δ,hz,hj,hr,hs,hq⟩

end Valid
end Competing.Calendar.Circuit
