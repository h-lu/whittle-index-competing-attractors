module
public import Solutions.Attempt.Local

/-! Starting later at an extreme can only suppress an exit. This order holds for the preclip crossing, including equality. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Function
open scoped Classical
namespace Competing

open Memory Memory.Node Colony
open Background Noise
namespace Attempt
variable {m p N K t u : ℕ} {P : Plan m p}

variable {a b s j l d : ℕ} {init : Bool} {R Q : ℕ → Prop} {x : Row m p N} {z w : Film m p N}

local notation "X" => showAt P (policy R a init K) (fun _ => pool init) z
local notation "Y" => showAt P (policy R b init K) (fun _ => pool init) z

theorem ordered (h : Isolated P R) (ht : p+2 ≤ max a b)
    (hl : init = false → b ≤ a) (hr : init = true → a ≤ b) (hv : R t) :
    (max a b ≤ t → (high (Y t)).card ≤ (high (X t)).card) ∧
    ∀ i, lane (X t i) → policy R a init K t (X t) i = true →
      policy R b init K t (Y t) i = true := by
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    have hh : max a b ≤ t → (high (Y t)).card ≤ (high (X t)).card := by
      intro he
      apply ordered_count (ht.trans he) (fun _ _ _ _ => rfl) (fun _ => rfl)
      intro k u hu U V i j hi
      have := k.isLt
      have hc : Common U V := common (by omega) (fun _ => rfl)
      have hj := (hc i j).mp hi
      by_cases hf : R u ∧ lane (U i)
      · have hp := (lane_ctrl (p := p) j).mp (hi ▸ hf.2)
        by_cases ha : policy R a init K u U i = true
        · rw [ha,(ih u (by omega) hf.1).2 i hf.2 ha];exact id
        rw [Bool.eq_false_iff.mpr ha]
        cases policy R b init K u V i
        · exact id
        simpa only [hp,Bool.not_false] using
          decreasing P (z u i) h.1 (h.2 u hf.1 j hp k (by rw [hu];exact hv))
      have hf' : ¬(R u ∧ lane (V i)) := fun q => hf ⟨q.1,(hc.lane_eq i).mpr q.2⟩
      rw [policy,policy,ite_eq_right hf,ite_eq_right hf',hi,hj]
      exact id
    refine ⟨hh,fun i hi => ?_⟩
    have hp : 0 < t := by
      by_contra! hz
      rw [show t = 0 by omega] at hi
      exact (show ¬lane (pool init : Node m p) by simp [lane_iff]) hi
    have hc : Common (X t) (Y t) := common hp (fun _ => rfl)
    rw [policy,policy,ite_eq_left (And.intro hv hi),ite_eq_left (And.intro hv ((hc.lane_eq i).mp hi))]
    split_ifs with h₁ h₂ h₃
    · exact id
    · intro he;have := hr he;omega
    · intro _;exact Bool.eq_true_of_not_eq_false fun hf => by have := hl hf;omega
    exact hc.less hi (hh (by omega))

theorem earlier (h : Isolated P R) (ha : p+2 ≤ a) (hab : a ≤ b)
    (ht : b ≤ t) (hr : R t) :
    Noise.boundary init K (Y t) → Noise.boundary init K (X t) := by
  have hc : Common (X t) (Y t) := common (by omega) (fun _ => rfl)
  unfold Noise.boundary rise fall
  rw [hc.labels]
  cases init
  · have hh := (ordered (z := z) (K := K) (init := false) (a := b) (b := a)
      h (by omega) (fun _ => hab) (by simp) hr).1 (by omega)
    simp only [Bool.false_eq_true,↓reduceIte];omega
  have hh := (ordered (z := z) (K := K) (init := true) (a := a) (b := b)
    h (by omega) (by simp) (fun _ => hab) hr).1 (by omega)
  simp only [↓reduceIte];omega

theorem include_test (h : Isolated P R) (ha : p+2 ≤ a) (hab : a ≤ b)
    (ht : s ≤ u) (he : alarm P R b s init K z) : alarm P R a u init K z := by
  obtain ⟨t,hu,hts,hr,hx⟩ := he
  exact ⟨t,hab.trans hu,hts.trans_le ht,hr,earlier h ha hab hu hr hx⟩

end Attempt
end Competing
