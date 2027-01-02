module
public import Solutions.Colony.Mirror

/-! The same C threshold partition works under reflection at all
sampled lags. From unsampled dates the observed bits are fair. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Function
open scoped Classical
namespace Competing

open Memory Memory.Node
namespace Colony
variable {m p N K L t u : ℕ}

open Birth
def FlipChoice (R : ℕ → Prop) (t : ℕ) (a b : Bool) :=
  (R t → b = !a) ∧ (¬R t → a = false ∧ b = false)

def Consistent (P : Plan m p) (R : ℕ → Prop) :=
  ∀ t (i j : Ctrl m), ref i = false → ref j = false →
    ∀ a b, FlipChoice R t a b → ∀ k : Age p, R (t+(k.val+1)) →
      P.thresholds (i,a) k + P.thresholds (j,b) k = 1

open Calendar
variable {n : ℕ} {B : Board n} {ε : ℚ} {θ : Trim n}

theorem consistent (h : B.Built ε θ) (d : ℕ) :
    Consistent (B.table.make ε θ) (residue n d) := by
  intro t i j hi hj a b ha k hk
  by_cases hs : k ∈ samples n
  · have ht : residue n d t := (show t ≡ t+(k.val+1) [MOD period n] from
      by simpa [ticks] using ((Nat.modEq_zero_iff_dvd.mpr (sampled hs)).symm.add_left t)).trans hk
    have h₁ := h.valid.fits.sampled h.slow θ hi hs
    have h₂ := h.valid.fits.sampled h.slow θ hj hs
    rw [ha.1 ht]
    cases a <;> simp only [Bool.not_false,Bool.not_true,h₁.1,h₁.2,h₂.1,h₂.2] <;> ring
  have hz : (B.table.make ε θ).excess k = 0 := by
    rw [Board.excess_eq,Memory.Table.excess,ite_eq_right (show k ∉ B.table.samples from hs)]
  have hv (i) (hi : ref i = false) (a : Bool) (hu : ¬residue n d t → a = false) :
      (B.table.make ε θ).thresholds (i,a) k = 1/2 := by
    by_cases ht : residue n d t
    · have hl : (B.table.make ε θ).line i k = 0 :=
        (control_lag B i hi k (aligned ht hk)).trans (ite_eq_right hs)
      simp [Plan.thresholds,Plan.base,hi,hz,Plan.move,hl]
    simp [Plan.thresholds,Plan.base,hi,hz,hu ht]
  rw [hv _ hi a (fun ht => (ha.2 ht).1),hv _ hj b (fun ht => (ha.2 ht).2)]
  norm_num

variable {P : Plan m p} {R : ℕ → Prop}
theorem common_birth {i : Ctrl m} (hi : ref i = false) (a : Bool) (f : Word p → ℚ) :
    P.device.birth i a f =
    Mass.flat _ (fun z => f (Birth.common P.thresholds (i,a) z)) := by
  cases a <;> simp only [Plan.device,Plan.pair,hi,↓reduceIte,outcome,two,Mass.push_apply,
    Function.comp_def,reduceCtorEq]

theorem reflect_birth (h : P.Admissible) (hc : Consistent P R)
    {i j : Ctrl m} (hi : ref i = false) (hj : ref j = false)
    {a b : Bool} (ha : FlipChoice R t a b)
    {f g : Node m p → ℚ} (hf : ∀ x y, Mirror R (t+1) x y → f x = g y) :
    P.device.go a (ctrl i) f = P.device.go b (ctrl j) g := by
  simp only [Hardware.go,Hardware.word,Mass.push_apply,common_birth hi,common_birth hj]
  rw [← Mass.flat_equiv Fin.revPerm (fun z => (g ∘ _) (Birth.common P.thresholds (j,b) z))]
  refine congrArg _ (funext fun z => hf _ _ (.words _ _ _ _ _ (fun l hl => ?_)))
  have hv : R (t+(l.val+1)) := by
    have hu := hl.2
    rwa [show t+1+(l.val-(0:Age p).val) = t+(l.val+1) by simp;omega] at hu
  exact common_complement h.C _ _ _ (hc t i j hi hj a b ha l hv) z

end Colony
end Competing
