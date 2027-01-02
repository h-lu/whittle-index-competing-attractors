module
public import Solutions.Noise.Separate

/-! Exact locality of a crossing test under translation, including the preceding artificial string. -/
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

theorem shift_path (hr : ∀ t, R (s+t) ↔ Q t) (t : ℕ) :
    showAt P (policy R (s+a) init K) x z (s+t) =
    showAt P (policy Q a init K)
      (showAt P (policy R (s+a) init K) x z s) (Chance.shift s z) t := by
  rw [later]
  have he : (fun t => policy (m := m) (p := p) (N := N) R (s+a) init K (s+t)) =
      policy Q a init K := by
    funext t y i
    simp only [policy,hr,Nat.add_lt_add_iff_left]
  rw [he]

theorem shift_iff (ha : p+2 ≤ a) (hr : ∀ t, R (s+t) ↔ Q t) :
    alarm P R (s+a) (s+b) init K z ↔ alarm P Q a b init K (Chance.shift s z) := by
  let pol : Colony.Rule m p N := policy R (s+a) init K
  let x : Row m p N := fun _ => pool init
  let y := showAt P pol x z s
  let v := Chance.shift s z
  let next : Colony.Rule m p N := policy Q a init K
  have he (t) (ht : a ≤ t) (hv : Q t) :
      Noise.boundary init K (showAt P pol x z (s+t)) ↔ Noise.boundary init K (showAt P next x v t) := by
    change Noise.boundary init K (showAt P (policy R (s+a) init K) x z (s+t)) ↔ _
    rw [shift_path hr]
    have hc : Common (showAt P next y v t) (showAt P next x v t) :=
      Background.common (by omega) (fun _ => rfl)
    have hh := same_count (P := P) (x := y) (y := x) ha ht hv
      (show Noise.agrees Q v v t from ⟨by intros;rfl,by intros;rfl⟩) init K
    unfold Noise.boundary rise fall
    rw [hc.labels,hh]
  constructor
  · rintro ⟨u,hu,hu',hv,hx⟩
    obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le (show s ≤ u by omega)
    have hq := (hr t).mp hv
    exact ⟨t,by omega,by omega,hq,(he t (by omega) hq).mp hx⟩
  rintro ⟨t,ht,ht',hv,hx⟩
  exact ⟨s+t,by omega,by omega,(hr t).mpr hv,(he t ht hv).mpr hx⟩

theorem local_test (ha : p+2 ≤ a) :
    Chance.Uses (Ico s (s+b)) (alarm (N := N) P R (s+a) (s+b) init K) := by
  intro z w h
  rw [propext (shift_iff ha (Q := fun t => R (s+t)) (fun _ => Iff.rfl) (z := z)),
    propext (shift_iff ha (Q := fun t => R (s+t)) (fun _ => Iff.rfl) (z := w))]
  exact timed (fun t ht => h (s+t) (mem_Ico.mpr ⟨by omega,by omega⟩))

theorem translated (h : P.Admissible) (ha : p+2 ≤ a)
    (hr : ∀ t, R (s+t) ↔ Q t) (ht : s+b ≤ u) :
    (reel h N u).pr (alarm P R (s+a) (s+b) init K) =
    (reel h N b).pr (alarm P Q a b init K) := by
  refine Eq.trans (Chance.iff _ (fun z => shift_iff ha hr (z := z))) ?_
  exact Chance.window _ _ (timed.comp Chance.ind) ht

end Attempt
end Competing
