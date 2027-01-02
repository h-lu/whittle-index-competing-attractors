module
public import Solutions.Birth.Physical

/-! Passive minus active birth measures for D controllers.
Single flips have exactly the prescribed off-diagonal correlations.
No assumption on the joint distribution at unchanged tape lags. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Function
open scoped Classical
namespace Competing.Memory.Calibration
open Node Mass Birth
variable {m p : ℕ} {i : Ctrl m} {k l : Age p} {A : Hardware m p} {P : Plan m p}

def change (A : Hardware m p) (i : Ctrl m) := A.birth i false - A.birth i true
def halfBit (k : Age p) (w : Word p) := readBit k w - 1/2
def prodBit (k l : Age p) (w : Word p) := halfBit k w * halfBit l w

theorem constant (h : A.Legal) (i : Ctrl m) (q) : change A i (fun _ => q) = 0 := by
  rw [change,LinearMap.sub_apply,prob_const (h.prob ..),prob_const (h.prob ..),sub_self]

theorem mean (h : P.Admissible) (hi : ref i = true) (k) :
    change P.device i (halfBit k) = P.move i k := by
  have ht := (h.valid i).change (ref i) k
  change P.device.birth i (!ref i) (readBit k) - P.device.birth i (ref i) (readBit k) = _ at ht
  rw [hi] at ht
  rw [show halfBit k = readBit k - fun _ => 1/2 from rfl,map_sub,constant h.legal,sub_zero]
  exact ht

theorem diagonal (h : A.Legal) (i k) : change A i (prodBit k k) = 0 := by
  have ht : prodBit k k = fun _ => 1/4 := by
    ext w
    unfold prodBit halfBit readBit
    split <;> norm_num
  rw [ht,constant h]

theorem steady (h : P.Admissible) (hi : ref i = true) (hk : P.move i k = 0)
    (hl : P.move i l = 0) : change P.device i (prodBit k l) = 0 := by
  have hv := h.valid i
  have he : push (P.pair i) Prod.snd (prodBit k l) = push (P.pair i) Prod.fst (prodBit k l) := by
    rw [push_apply,push_apply,← basis,← basis _ (prodBit k l ∘ Prod.fst)]
    refine sum_congr rfl fun a _ => ?_
    rcases (plus_coeff hv.law.1 a).eq_or_lt with ha|ha
    · rw [← ha,zero_mul,zero_mul]
    have ht : a.1 k = a.2 k := by_contra fun hn => (hv.support a ha k hn).1 hk
    have hu : a.1 l = a.2 l := by_contra fun hn => (hv.support a ha l hn).1 hl
    simp [prodBit,halfBit,readBit,ht,hu]
  simp only [change,LinearMap.sub_apply,Plan.device,outcome,hi,
    Bool.false_eq_true,ite_false,ite_true,he,sub_self]

theorem flat_off (hkl : k ≠ l) : flat (Word p) (prodBit k l) = 0 := by
  have he : prodBit k l = (1/4:ℚ) • fun w => spin k w * spin l w := by
    ext w;simp [prodBit,spin,halfBit];ring
  rw [he,map_smul,spin_pair,ite_eq_right hkl,smul_zero]

theorem tuned (h : P.Admissible) (hi : ref i = true) {t}
    (ht : P.tune i = some t) (k l) :
    change P.device i (prodBit k l) =
      (dir (P.move i k) * t k l + dir (P.move i l) * t l k)/4 := by
  have hb := h.tilt i hi t ht
  by_cases he : k = l
  · subst l;rw [diagonal h.legal,hb.diag];ring
  rw [change,LinearMap.sub_apply,h.reference hi,flat_off he,sub_zero]
  have hd : P.Dword i = single (P.move i) t := by ext;simp [Plan.Dword,ht]
  simp only [Plan.device,outcome,Plan.pair,hi,ite_true,Bool.false_eq_true,ite_false,hd]
  exact hb.pair he

end Competing.Memory.Calibration
