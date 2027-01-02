module
public import Solutions.Signal.Discrepancy
public import Solutions.Detector.Receivers

/-! Use one positive copy to apply a reservoir shift at a selected period. Its effect on the actual two-dimensional screen has no component in the other direction. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Function
open scoped Classical
namespace Competing

open Memory Memory.Node Colony
open Empirical Calibration
namespace Signal
variable {m p n : ℕ} {P : Plan m p} {A : Hardware m p}
variable {v : V (size m p)} {b : Budget} {t : ℕ}

open Calendar Calendar.Logic Calendar.Logic.Gate
variable {I : Type} [Fintype I] {U : Logic.Table I} {j j' : Fin U.circuit.n}
  {g : Gate I} {a d : Bool}
local notation "C" => U.circuit
local notation "M" => U.circuit.n

open Real
def impulse (U : Logic.Table I) (d : Bool) (r : ℕ → ℝ) (i : ℕ) :=
  let j := U.receiver d false
  if i % period U.circuit.n = stamp j-1 then
    r (i/period U.circuit.n) / (U.coeff d j:ℝ) else 0

local notation "L" => period U.circuit.n
local notation "J" => U.receiver d false
variable {r : ℕ → ℝ} {A₀ : ℝ} {s : ℕ}

theorem cost_impulse (hh : ∀ t, |r t| ≤ A₀) (i : ℕ) :
    |impulse U d r i| ≤ A₀ / (U.coeff d J:ℝ) := by
  have hp : 0 < (U.coeff d J:ℝ) := Rat.cast_pos.mpr (U.positive_copy (U.group_receiver ..))
  rw [impulse]
  split
  · rw [abs_div,abs_of_pos hp]
    exact div_le_div_of_nonneg_right (hh _) hp.le
  rw [abs_zero]
  exact div_nonneg ((abs_nonneg _).trans (hh 0)) hp.le

theorem silent_impulse (hh : ∀ t, t < s → r t = 0) (hi : t < s*L) :
    impulse U d r t = 0 := by
  simp [impulse,hh _ ((Nat.div_lt_iff_lt_mul (length_pos _)).mpr hi)]

theorem view_inc (G : Screen m) (A : Hardware m p) (a t) :
    Innovation.increment (Innovation.view G A a t) = (G.bit a t:ℝ) := by
  simp [Innovation.increment,Innovation.view,Screen.row];ring

theorem period_drift (A : Hardware (2*U.circuit.n) (memory U.circuit.n)) (w δ : ℚ)
    (r : ℕ → ℝ) (l : ℕ) :
    (∑ i ∈ range L, impulse U d r (l*L+i) *
      Innovation.increment (Innovation.view (U.projection w δ) A a (l*L+i+1))) =
      if a = d then r l else 0 := by
  have hp : 0 < stamp J := slot_pos _
  have hh : stamp J - 1 < L := (Nat.sub_le ..).trans_lt (phase_lt _)
  rw [sum_eq_single (stamp J - 1)]
  · have he : (U.projection w δ).bit a (l*L+(stamp J-1)+1) = U.coeff a J := by
      change sampleAt _ _ = _
      rw [add_assoc,Nat.sub_add_cancel hp,sample_mod _ _ (stamp J) (by simp [Nat.ModEq]),sample_phase]
    have hf : (l*L+(stamp J-1))/L = l := by
      rw [add_comm,Nat.add_mul_div_right _ _ (length_pos _),Nat.div_eq_of_lt hh,zero_add]
    rw [view_inc,he]
    have hm : (l*L+(stamp J-1)) % L = stamp J - 1 := by simp [Nat.mod_eq_of_lt hh]
    simp only [impulse,hf,hm,ite_true]
    split
    next h =>
      subst a
      exact div_mul_cancel₀ _ (Rat.cast_pos.mpr (U.positive_copy (U.group_receiver ..))).ne'
    next h => rw [U.other_copy (U.group_receiver ..) h,Rat.cast_zero,mul_zero]
  · intro i hi hn
    simp [impulse,Nat.mod_eq_of_lt (mem_range.mp hi),hn]
  exact fun hn => (hn (mem_range.mpr hh)).elim

def drift (r : ℕ → ℝ) (d a : Bool) (l : ℕ) := if a = d then ∑ i ∈ range l, r i else 0

theorem raw_drift (P : Plan (2*U.circuit.n) (memory U.circuit.n)) (w δ : ℚ)
    {Ω : Type} (X : Ω → ℕ → Row (2*U.circuit.n) (memory U.circuit.n) b.N)
    (z : Ω) (l : ℕ) :
    Chance.partialSum X (Innovation.adjusted P b (impulse U d r)
        (fun i => Innovation.view (U.projection w δ) P.device a (i+1))) (l*L) z =
      rawSum (U.projection w δ) P b (X z) a L l - drift r d a l := by
  simp only [Chance.partialSum,Innovation.adjusted,sum_sub_distrib,rawSum]
  refine congrArg (_ - ·) ?_
  rw [Innovation.blocks]
  simp only [period_drift,drift]
  by_cases h : a = d <;> simp [h]

open Innovation
theorem shift_max {P : Plan (2*U.circuit.n) (memory U.circuit.n)}
    {w δ : ℚ} {Ω : Type} {μ : Chance Ω} {T : ℕ} {h : P.Admissible} {c R B : ℝ}
    {X : Ω → ℕ → Row (2*U.circuit.n) (memory U.circuit.n) b.N}
    (hx : Law h b μ T X) (hc : Margin h c) (hv : ∀ i, |impulse U d r i / √b.N| ≤ c)
    (hg : ∀ i j, |view (U.projection w δ) P.device a (i+1) j| ≤ B) (hr : 0 < R) :
    (tilt hx hc hv).law.pr (fun z => ∃ l, l*L ≤ T ∧
      R ≤ |rawSum (U.projection w δ) P b (X z) a L l - drift r d a l|) ≤
        T * B^2 / R^2 := by
  have hh := tilted_maximal hx hc hv
    (F := fun i => view (U.projection w δ) P.device a (i+1)) (fun i _ => hg i) hr
  refine le_trans ((tilt hx hc hv).law.incl ?_) hh
  rintro z ⟨l,hl,hw⟩
  exact ⟨l*L,hl,by rw [raw_drift];exact hw⟩

end Signal
end Competing
