module
public import Solutions.Birth.Moments

/-! Turn signed slopes and the passive C excess into actual birth
laws. All C controllers share a single partition for both actions.
All D controllers have exactly the same reference distribution. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset
open scoped Classical
namespace Competing.Memory
open Mass
variable {m p : ℕ}

structure Plan (m p : ℕ) where
  ε : ℚ
  width : Ctrl m → ℚ
  line : Ctrl m → Birth.Field p
  excess : Birth.Field p
  tune : Ctrl m → Option (Birth.Tilt p)

namespace Plan
open Birth
variable (P : Plan m p)

def ρ := 1-64*P.ε
def move (i) (k : Age p) := P.line i k / P.ρ^(k.val+1)
def base (i : Ctrl m) (k) := 1/2 + if ref i then 0 else P.excess k
def thresholds (j : Ctrl m × Bool) (k) :=
  P.base j.1 k + if ref j.1 || !j.2 then 0 else P.move j.1 k

def Dword (i : Ctrl m) (w : Word p) : Mass (Word p) :=
  match P.tune i with
  | none => many (P.move i) w
  | some t => single (P.move i) t w

def pair (i : Ctrl m) : Joint p := if ref i then coupled (P.Dword i)
  else two P.thresholds (i,false) (i,true)

def device : Hardware m p where
  ε := P.ε
  width := P.width
  responsive i := decide (∃ k, P.line i k ≠ 0)
  birth i a := outcome (P.pair i) (ref i) a
  fair := flat _

structure Admissible : Prop where
  eps : 0 < P.ε
  survive : 0 < P.ρ
  widths : ∀ i, 0 < P.width i
  total : ∑ i, P.width i = 13
  one : P.width (c1 m) = 1/5
  two : P.width (c2 m) = 4/5
  neutral : ∀ k, P.line (d0 m) k = 0
  D : ∀ i, ref i = true → ∀ k, rate (P.move i) k ≤ 1
  tilt : ∀ i, ref i = true → ∀ t, P.tune i = some t → Birth.Budget (P.move i) t
  C : ∀ j k, P.thresholds j k ∈ Set.Icc (0:ℚ) 1

theorem idle {i} : P.device.responsive i = false ↔ ∀ k, P.line i k = 0 := by
  simp [device]

namespace Admissible
variable {P} (h : P.Admissible)
include h

theorem conditional {i} (hi : ref i = true) (w) : prob (P.Dword i w) := by
  rw [Dword]
  split
  · exact many_prob _ _
  next t ht => exact (h.tilt i hi t ht).valid _

theorem reference {i} (hi : ref i = true) :
    P.device.birth i true = flat (Word p) := by
  simp only [device,pair,outcome,hi,ite_true]
  exact coupled_fst (h.conditional hi)

theorem valid (i) : Birth.Valid (P.pair i) (P.base i) (P.move i) := by
  rw [pair]
  split
  next hi =>
    have hb : P.base i = fair p := by ext;simp [base,hi,fair]
    rw [hb]
    cases ht : P.tune i with
    | none =>
      rw [show P.Dword i = many (P.move i) by ext; simp [Dword,ht]]
      exact many_valid (h.D i hi)
    | some t =>
      rw [show P.Dword i = single (P.move i) t by ext; simp [Dword,ht]]
      exact (h.tilt i hi t ht).joint
  next hi =>
    have hf : ref i = false := Bool.eq_false_iff.mpr hi
    have he : P.thresholds (i,false) = P.base i := by ext;simp [thresholds]
    rw [← he]
    exact common_valid h.C _ _ fun k => by simp [thresholds,hf]

theorem legal : P.device.Legal := by
  refine ⟨h.eps,h.survive,h.widths,h.total,h.one,h.two,P.idle.mpr h.neutral,fun i hi => ?_,
    fun i a => (h.valid i).probability _ _,flat_prob _⟩
  exact (h.valid i).zero (fun k => by simp [move,P.idle.mp hi k]) _

theorem balanced : P.device.Balanced P.excess := by
  refine ⟨bit_mean,fun i k => ?_⟩
  simp only [device,outcome,ite_true]
  exact (h.valid i).start k

theorem line_eq (i k) : P.device.line i k = P.line i k := by
  have ht := (h.valid i).change (ref i) k
  change P.device.birth i (!ref i) (readBit k) - P.device.birth i (ref i) (readBit k) =
    P.line i k / P.ρ^(k.val+1) at ht
  have hh := (eq_div_iff (pow_pos h.survive (k.val+1)).ne').mp ht
  rw [Hardware.line,Hardware.slope]
  have he : P.device.ρ = P.ρ := rfl
  rw [he]
  cases hi : ref i <;> rw [hi] at hh <;> simp only [Bool.not_false,Bool.not_true,
    Bool.false_eq_true,↓reduceIte] at * <;> linarith

theorem slope_eq (i k) : P.device.slope i k =
    if ref i then -P.line i k else P.line i k := by
  rw [← h.line_eq,Hardware.line]
  split <;> simp

theorem margins (hD : ∀ i, ref i = true → ∑ k, P.line i k = 0)
    (hC : ∀ i, ref i = false → 0 < 1 + ∑ k, P.line i k) : P.device.slopes := by
  intro i
  cases hi : ref i
  · simpa only [h.slope_eq,hi,Bool.false_eq_true,↓reduceIte] using hC i hi
  simp only [h.slope_eq,hi,ite_true,sum_neg_distrib,hD i hi,neg_zero,add_zero,zero_lt_one]

end Admissible
end Plan
end Competing.Memory
