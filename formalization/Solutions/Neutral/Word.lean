module
public import Solutions.Neutral.Margins

/-! The same weighted sum of C-bit means fixes both the stationary
prefix and the outer quota band. All constants here are rational. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset
open scoped Classical
namespace Competing.Memory.Hardware
open Node
variable {m p : ℕ} {A : Hardware m p} {v : QVec (size m p)}
  {T : Tuning m p} {b : Age p → ℚ}

structure Scaled (A : Hardware m p) (b : Age p → ℚ) (T : Tuning m p) : Prop where
  balanced : A.Balanced b
  wide : 8 ≤ A.width (d0 m)
  pos : 0 < A.offset b
  small : A.offset b < 1/10000
  quotas : ∀ q ∈ T.J.closed, 1/2 ≤ q ∧ q ≤ 1/2 + (A.ε:ℝ)*A.offset b/20
  thin : T.radius ≤ A.ε*A.offset b/2

theorem Legal.band (h : A.Legal) (s : A.Scaled b T) (v) :
    Band (A.pack v T) A.ε (A.offset b) := by
  have he := h.survive
  rw [ρ] at he
  have hv := Rat.cast_pos (K := ℝ) |>.mpr h.eps
  refine ⟨hv,?_,Rat.cast_pos.mpr s.pos,?_,h.center_real s.balanced,?_,
    (h.through_first).symm.le,s.quotas,?_⟩
  · exact_mod_cast (sub_pos.mp he)
  · simpa using (Rat.cast_lt (K := ℝ) |>.mpr s.small)
  · change before A.π (D₀ m p) + _ ≤ through A.π (D₀ m p)
    rw [h.before_neutral]
    linarith [mul_le_mul_of_nonneg_left
      (by exact_mod_cast s.wide : (8:ℝ) ≤ A.width (d0 m)) hv.le]
  change (T.radius:ℝ) ≤ _
  exact_mod_cast s.thin

theorem Legal.common (h : A.Legal) (s : A.Scaled b T)
    (hs : A.slopes) (hv : StrictAnti v) (hz : v (D₀ m p) = 0)
    (hj : T.J.nontrivial) (hr : 0 < T.radius) :
    Anchor (A.pack v T) h.Q (p+2) (1-64*(A.ε:ℝ)) := by
  have hh := h.anchor hs hv hz (T := T) hj hr (fun _ hq => (h.band s v).split hq)
  simpa only [ρ,Rat.cast_sub,Rat.cast_mul,Rat.cast_ofNat,Rat.cast_one] using hh

end Competing.Memory.Hardware
