module
public import Solutions.Background.Single

/-! Common controller labels under common reset draws. A difference at the C boundary shifts every C rank by the same amount. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Function
open scoped Classical
namespace Competing

open Memory Memory.Node Colony
namespace Background
variable {m p N K t u : ℕ} {P : Plan m p}

variable {x y : Row m p N} {z w : Film m p N}
    {π σ : Colony.Rule m p N} {i : Fin N}

def Common (x y : Row m p N) := ∀ i j, x i = ctrl j ↔ y i = ctrl j

theorem common (ht : 0 < t)
    (hh : ∀ i, (z (t-1) i).1 = (w (t-1) i).1) :
    Common (showAt P π x z t) (showAt P σ y w t) := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht.ne'
  intro i j
  rw [Colony.succ,Colony.succ,advance,advance,destination,destination,show (z t i).1 = (w t i).1 from hh i]

namespace Common
variable (h : Common x y)
include h

theorem swap : Common y x := fun i j => (h i j).symm
theorem lane_eq (i) : lane (x i) ↔ lane (y i) := by rw [lane_iff,lane_iff,h i,h i]
theorem labels : cohort x = cohort y := by ext;rw [cohort_iff,cohort_iff,h.lane_eq]
theorem equal (hi : lane (x i)) : x i = y i := by
  rcases lane_iff.mp hi with he|he <;> exact he.trans ((h i _).mp he).symm
theorem rank (hi : lane (x i)) :
    Colony.before (Colony.label x) (cohort x) i = Colony.before (Colony.label y) (cohort y) i := by
  rw [← h.labels]
  apply congrArg card
  apply filter_congr
  intro j hj
  simp only [Colony.label,h.equal hi,h.equal ((cohort_iff ..).mp hj)]
theorem less (hi : lane (x i)) (hl : (high y).card ≤ (high x).card)
    (ha : take K x i = true) : take K y i = true := by
  simp only [take,decide_eq_true_eq,first_place _ hi,first_place _ ((h.lane_eq _).mp hi),
    h.rank hi] at ha ⊢
  omega
theorem same (hi : lane (x i)) (hl : (high x).card = (high y).card) :
    take K x i = take K y i := Bool.eq_iff_iff.mpr
      ⟨h.less hi hl.ge,h.swap.less ((h.lane_eq _).mp hi) hl.le⟩

end Common

theorem ordered_count (ht : p+2 ≤ t)
    (hh : ∀ s, t-(p+2) ≤ s → s < t → ∀ i, (z s i).1 = (w s i).1)
    (he : ∀ i, (z (t-1) i).2 = (w (t-1) i).2)
    (ha : ∀ (k : Age p) u, u+(k.val+1) = t →
      let X := showAt P π x z u
      let Y := showAt P σ y w u
      ∀ i j, X i = ctrl j →
        issue P (z u i) j (σ u Y i) k = true → issue P (z u i) j (π u X i) k = true) :
    (high (showAt P σ y w t)).card ≤ (high (showAt P π x z t)).card := by
  let s := t-(p+2)
  apply card_le_card
  intro i hi
  have hz : Together (transpose (Chance.shift s z) i) (transpose (Chance.shift s w) i) :=
    ⟨fun j hj => hh (s+j) (by unfold s;omega) (by unfold s;omega) i,
     by simp only [transpose,Chance.shift,show s+(p+1)=t-1 by unfold s;omega];exact he i⟩
  rw [high_iff] at hi ⊢
  have hv := hz.final (on_film P π x z s i) (on_film P σ y w s i)
    (fun k j hj => ha k (s+time k) (by have := k.isLt;unfold s time;omega) i j hj)
  rw [show s+(p+2) = t by unfold s;omega] at hv
  exact hv hi

theorem equal_count (ht : p+2 ≤ t)
    (hh : ∀ s, s < t → ∀ i, (z s i).1 = (w s i).1)
    (he : ∀ i, (z (t-1) i).2 = (w (t-1) i).2)
    (ha : ∀ (k : Age p) u, u+(k.val+1) = t →
      let X := showAt P π x z u
      let Y := showAt P σ y w u
      ∀ i j, X i = ctrl j → π u X i = σ u Y i) :
    (high (showAt P π x z t)).card = (high (showAt P σ y w t)).card := by
  apply le_antisymm
  · apply ordered_count ht (fun u _ hu i => (hh u hu i).symm) (fun i => (he i).symm)
    intro k u hu X Y i j hj
    have := k.isLt
    have hc : Common (showAt P π x z u) (showAt P σ y w u) :=
      common (by omega) (hh _ (by omega))
    rw [ha k u hu i j ((hc i j).mpr hj)];exact id
  apply ordered_count ht (fun u _ => hh u) he
  intro k u hu X Y i j hj
  rw [ha k u hu i j hj];exact id

end Background
end Competing
