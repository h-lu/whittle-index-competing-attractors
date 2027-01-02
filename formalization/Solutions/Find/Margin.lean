module
public import Solutions.Outer.Select

/-! A rational margin, independent of the word law and of the
quota, for every test in the finite landing argument. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset
open scoped Classical
namespace Competing
open Memory
namespace Calendar
variable {n t : ℕ} {P : Layout n} {w κ δ ε : ℚ} {β q : ℝ}

theorem Pattern.lower {x : Fin n → ℝ} (h : Pattern P w δ β x)
    (ht : ¬t ≡ 0 [MOD period n]) : (δ:ℝ)/2 ≤ (P.board w δ).wave β x t := by
  let B := P.board w δ
  have he := (Nat.mod_modEq t (period n)).symm
  have hp : 0 < (δ:ℝ) := h.spacing.lower
  have hm : (δ:ℝ) < 1/10000 := h.okay.delta.2
  have hq := h.quota.2
  rcases mode_cases n (t % period n) with hz|hh|⟨i,hi⟩|⟨i,hi⟩|ho
  · exact (ht (by rw [← hz]; exact he)).elim
  · have hu : t ≡ half n [MOD period n] := by rw [← hh];exact he
    rw [h.okay.opposite_wave β hu]
    have hz : ∑ i, (B.W i (0,true):ℝ)*x i = 0 := by
      simp only [B,Layout.board,h.opp,Rat.cast_zero,zero_mul,sum_const_zero]
    rw [hz,mul_zero,add_zero]
    change _ ≤ (δ:ℝ) - β
    linarith
  · have hu : t ≡ slot i.succ [MOD period n] := by rw [← hi];exact he
    linarith [(h.slot_range hu).1]
  · have hu : t ≡ half n + slot i.succ [MOD period n] := by rw [← hi];exact he
    rw [h.okay.weak_wave β hu]
    have ht' : 0 ≤ ∑ j, (B.W j (i.succ,true):ℝ)*x j :=
      sum_nonneg fun j _ => mul_nonneg (Rat.cast_nonneg.mpr (h.valid.cross ..)) (h.bounds j).1
    change _ ≤ (δ:ℝ)-β+B.η + _
    have h5 : 0 < (B.η:ℝ) := h.okay.eta.1
    exact le_add_of_le_of_nonneg (by linarith) (mul_nonneg h.okay.lam.le ht')
  have ha := (abs_le.mp (h.okay.adjust β h.bounds le_add_self (later n t))).1
  rw [Board.base_blank _ β le_add_self (Nat.mod_lt _ (length_pos n)) ((later n t).trans he) ho] at ha
  change -(star n*(w:ℝ)) ≤ B.wave β x t - ((δ:ℝ)-β+4) at ha
  change _ ≤ B.wave β x t
  linarith [h.spacing.budget]

theorem Board.Valid.saturated {B : Board n} (h : B.Valid) {i : Fin n} {y z : ℝ}
    (hs : (y ≤ B.start i ∧ z ≤ B.start i) ∨
      ((B.start i:ℝ) + B.lam ≤ y ∧ (B.start i:ℝ) + B.lam ≤ z)) :
    B.z i y = B.z i z := by
  rcases hs with ⟨hy,hz⟩|⟨hy,hz⟩
  · have he (s : ℝ) (hs : s ≤ B.start i) : B.z i s = 0 :=
      read_zero (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hs) h.lam.le)
    exact (he y hy).trans (he z hz).symm
  have he (s : ℝ) (hs : (B.start i:ℝ) + B.lam ≤ s) : B.z i s = 1 :=
    read_one ((le_div_iff₀ h.lam).mpr (by linarith))
  exact (he y hy).trans (he z hz).symm

namespace Circuit
variable {X : Type} [Fintype X] {C : Circuit X} {on : X → Bool}
  {θ : Trim C.n} {v : Values C.n} {i : Fin C.n}

namespace Setting
variable (h : C.Setting on) (hp : C.layout.Room w δ)
    (hq : β ∈ Set.Icc 0 ((δ:ℝ)/20))
include h hp hq

theorem gap_gate (hi : ¬ C.openInput t i) :
    let B := C.layout.board w δ
    let y := C.schedule on w δ β t
    y + δ ≤ (B.start i:ℝ) ∨ (B.start i:ℝ) + w + δ ≤ y := by
  have hg := h.pattern hp hq
  dsimp only
  by_cases he : ∃ j : Fin C.n, t ≡ slot j.succ [MOD period C.n]
  · obtain ⟨j,hj⟩ := he
    have hy : |C.schedule on w δ β t - level j| ≤ (C.layout.segment w:ℝ) := hg.near hj
    rcases lt_trichotomy i j with hl|rfl|hr
    · left;linarith [hp.loc i,(abs_le.mp hy).2,hp.gap' hl,
        neg_le_abs (((C.layout.board w δ).start i:ℝ)-level i),hp.rate',hp.real,
        abs_nonneg (C.schedule on w δ β t-(level j:ℝ))]
    · have hh := h.unchanged (show C.group i ≠ C.inp from fun he => hi ⟨he,hj⟩) (ratio hp hq)
      rw [h.own hp hq i hj]
      split at hh
      · exact .inr (by linarith [hp.real,hp.rate',mul_le_mul_of_nonneg_left hh hp.real.le])
      exact .inl (by linarith [hp.real,hp.rate',mul_le_mul_of_nonneg_left hh hp.real.le])
    right;linarith [hp.loc i,(abs_le.mp hy).1,hp.gap' hr,
      le_abs_self (((C.layout.board w δ).start i:ℝ)-level i),hp.rate',hp.real,
      abs_nonneg (C.schedule on w δ β t-(level j:ℝ))]
  push Not at he
  have hs : C.schedule on w δ β t < 7 := by
    by_cases ht : t ≡ 0 [MOD period C.n]
    · have hv : C.schedule on w δ β t = -1 - (δ:ℝ) - β := hg.marker ht
      linarith [hq.1,hp.lower]
    exact (hg.elsewhere ht he).2
  exact .inl (by linarith [hg.okay.start_pos i,show (δ:ℝ) < 1/10000 from hg.okay.delta.2])

theorem margin {y : ℝ} (hy : |y - C.schedule on w δ β t| ≤ (δ:ℝ)/2) :
    C.Aligned on w δ β t y := by
  have hg := h.pattern hp hq
  have hh := abs_le.mp hy
  constructor
  · rw [full]
    split
    next ht =>
      have hs : C.schedule on w δ β t = -1 - (δ:ℝ) - β := hg.marker ht
      exact read_one (by linarith [hp.lower,hq.1])
    next ht =>
      have hs : (δ:ℝ)/2 ≤ C.schedule on w δ β t := hg.lower ht
      exact read_zero (by linarith)
  intro i hi
  refine Eq.trans ?_ (congrFun (congrFun hg.gates t) i)
  change _ = (C.layout.board w δ).z i (C.schedule on w δ β t)
  apply hg.okay.saturated
  rcases h.gap_gate hp hq hi with hs|hs
  · exact .inl ⟨by linarith [hp.lower],by linarith [hp.lower]⟩
  rw [show (C.layout.board w δ).lam = w from rfl]
  exact .inr ⟨by linarith [hp.lower],by linarith [hp.lower]⟩

end Setting
end Circuit
end Calendar
end Competing
