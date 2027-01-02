module
public import Solutions.Locked.Positions

/-! Local algebraic conditions for a single marker. We verify every
cutoff on the full periodic scalar wave under these conditions. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset
namespace Competing.Calendar
variable {n t : ℕ} {i j : Fin n} {x : Fin n → ℝ} {P : Layout n} {w δ : ℚ} {β : ℝ}

def Board.drive (B : Board n) (β : ℝ) (x : Fin n → ℝ) (i : Fin n) :=
  1/2 - β/B.lam - (if B.input i then 0 else (B.cost i:ℝ)) +
    (if B.ext i then 12 else 0) + ∑ j, (B.W j (i.succ,false):ℝ)*x j

structure Pattern (P : Layout n) (w δ : ℚ) (β : ℝ) (x : Fin n → ℝ) : Prop where
  valid : P.Valid
  spacing : P.Room w δ
  quota : β ∈ Set.Icc 0 ((δ:ℝ)/20)
  bounds : ∀ i, x i ∈ Set.Icc (0:ℝ) 1
  zero : ∑ i, (P.W i (0,false):ℝ)*x i = 0
  opp : ∀ i, P.W i (0,true) = 0
  own : ∀ i, x i = read ((P.board w δ).drive β x i)

namespace Pattern
variable (h : Pattern P w δ β x)
include h

theorem okay : (P.board w δ).Valid := h.spacing.ready h.valid

theorem within : |β| ≤ (δ:ℝ)/20 := by rw [abs_of_nonneg h.quota.1];exact h.quota.2

theorem direct (he : t ≡ slot i.succ [MOD period n]) :
    let B := P.board w δ
    B.raw i (B.wave β x t) = B.drive β x i := by
  let B := P.board w δ
  have hb : B.Valid := h.okay
  change B.raw i (B.wave β x t) = B.drive β x i
  rw [Board.raw,hb.direct_wave β he,Board.start,Board.drive]
  push_cast
  simp only [apply_ite Rat.cast,Rat.cast_mul,Rat.cast_zero,Rat.cast_ofNat]
  field_simp [hb.lam.ne']
  split_ifs <;> ring

theorem marker (he : t ≡ 0 [MOD period n]) :
    (P.board w δ).wave β x t = -1 - (δ:ℝ) - β := by
  rw [h.okay.marker_wave β he]
  have hz : ∑ i, ((P.board w δ).W i (0,false):ℝ)*x i = 0 := h.zero
  rw [hz,mul_zero,add_zero];rfl

theorem elsewhere (ht : ¬t ≡ 0 [MOD period n])
    (hn : ∀ i : Fin n, ¬t ≡ slot i.succ [MOD period n]) :
    (P.board w δ).wave β x t ∈ Set.Ioo (0:ℝ) 7 := by
  let B := P.board w δ
  have he := (Nat.mod_modEq t (period n)).symm
  have hp : 0 < (δ:ℝ) := h.spacing.lower
  have hm : (δ:ℝ) < 1/10000 := h.okay.delta.2
  have h1 := h.quota.1
  have h2 := h.quota.2
  have ha := abs_le.mp (h.okay.adjust β h.bounds le_add_self (later n t))
  rcases mode_cases n (t % period n) with hz|hh|⟨i,hi⟩|⟨i,hi⟩|ho
  · exact (ht (by rw [← hz]; exact he)).elim
  · have hu : t ≡ half n [MOD period n] := by rw [← hh];exact he
    rw [h.okay.opposite_wave β hu]
    have hz : ∑ i, (B.W i (0,true):ℝ)*x i = 0 := by
      simp only [B,Layout.board,h.opp,Rat.cast_zero,zero_mul,sum_const_zero]
    rw [hz,mul_zero,add_zero]
    change (δ:ℝ) - β ∈ _
    constructor <;> linarith
  · exact (hn i (by rw [← hi]; exact he)).elim
  · have hu : t ≡ half n + slot i.succ [MOD period n] := by rw [← hi];exact he
    rw [Board.base_weak _ β le_add_self ((later n t).trans hu)] at ha
    have ht' : 0 ≤ ∑ j, (B.W j (i.succ,true):ℝ)*x j :=
      sum_nonneg fun j _ => mul_nonneg (Rat.cast_nonneg.mpr (h.valid.cross ..)) (h.bounds j).1
    have h3 : B.δ = δ := rfl
    have h4 : B.lam = w := rfl
    change  -(star n*(B.lam:ℝ)) ≤ B.wave β x t - ((B.δ:ℝ)-β+B.η) ∧
      B.wave β x t - ((B.δ:ℝ)-β+B.η) ≤ star n*(B.lam:ℝ) at ha
    rw [h3,h4] at ha
    constructor
    · rw [h.okay.weak_wave β hu]
      change 0 < (δ:ℝ)-β+B.η + _
      have h5 : 0 < (B.η:ℝ) := h.okay.eta.1
      exact add_pos_of_pos_of_nonneg (by linarith) (mul_nonneg h.okay.lam.le ht')
    change B.wave β x t < _
    have h5 : (B.η:ℝ) < 1/1000000 := h.okay.eta.2
    linarith [h.spacing.budget]
  rw [Board.base_blank _ β le_add_self (Nat.mod_lt _ (length_pos n)) ((later n t).trans he) ho] at ha
  change -(star n*(w:ℝ)) ≤ B.wave β x t - ((δ:ℝ)-β+4) ∧
    B.wave β x t - ((δ:ℝ)-β+4) ≤ star n*(w:ℝ) at ha
  change B.wave β x t ∈ _
  constructor <;> linarith [h.spacing.budget]

end Pattern
end Competing.Calendar
