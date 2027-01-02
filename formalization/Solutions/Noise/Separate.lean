module
public import Solutions.Noise.Factor
public import Solutions.Background.Common

/-! The observation at an isolated date sees only reservoir coins on that residue. The action before the start is prescribed. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Function
open scoped Classical
namespace Competing

open Memory Memory.Node Colony
open Background Real
namespace Noise
variable {m p N K t u : ℕ} {P : Plan m p}

variable {a b : ℕ} {R : ℕ → Prop} {z w : Film m p N} {init : Bool} {x y : Row m p N}

def agrees (R : ℕ → Prop) (z w : Film m p N) (t : ℕ) :=
  (∀ u, u < t → ∀ i, (z u i).1 = (w u i).1) ∧
  (∀ u, u < t → R (u+1) → ∀ i, (z u i).2 = (w u i).2)

theorem same_count (ha : p+2 ≤ a) (ht : a ≤ t) (hr : R t)
    (hz : agrees R z w t) (init : Bool) (K : ℕ) :
    let pol := policy R a init K
    (high (showAt P pol x z t)).card = (high (showAt P pol y w t)).card := by
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    apply equal_count (by omega) hz.1 (hz.2 _ (by omega) (by rwa [Nat.sub_add_cancel (by omega)]))
    intro k u hu X Y i j hj
    have := k.isLt
    have hc : Common X Y := common (by omega) (hz.1 _ (by omega))
    have he : X i = Y i := hj.trans ((hc i j).mp hj).symm
    by_cases h : R u ∧ lane (X i)
    · have hh : R u ∧ lane (Y i) := ⟨h.1,(hc.lane_eq _).mp h.2⟩
      rw [policy,policy,ite_eq_left h,ite_eq_left hh]
      split
      · rfl
      next hlu =>
        apply hc.same h.2
        exact ih u (by omega) (by omega) h.1
          ⟨fun r h' => hz.1 r (by omega),fun r h' => hz.2 r (by omega)⟩
    simp only [policy,← he,ite_eq_right h]

def boundary (b : Bool) (K : ℕ) (x : Row m p N) :=
  if b then fall x K else rise x K

def alarm (P : Plan m p) (R : ℕ → Prop) (a b : ℕ) (init : Bool) (K : ℕ) (z : Film m p N) :=
  ∃ t, a ≤ t ∧ t < b ∧ R t ∧ boundary init K
    (showAt P (policy R a init K) (fun _ => pool init) z t)

theorem same_alarm (ha : p+2 ≤ a) (hz : agrees R z w b) :
    alarm P R a b init K z ↔ alarm P R a b init K w := by
  refine exists_congr fun t => and_congr_right fun ht => and_congr_right fun hb =>
    and_congr_right fun hr => ?_
  let pol : Colony.Rule m p N := policy R a init K
  let x : Row m p N := fun _ => pool init
  have hc : Common (showAt P pol x z t) (showAt P pol x w t) := common (by omega) (hz.1 _ (by omega))
  have he := same_count (P := P) (x := x) (y := x) ha ht hr
    (show agrees R z w t from ⟨fun u h => hz.1 u (by omega),fun u h => hz.2 u (by omega)⟩) init K
  unfold boundary fall rise
  rw [hc.labels,he]

theorem skips_alarm (ha : p+2 ≤ a) (ht : ¬R (t+1) ∨ b ≤ t) :
    skips (N := N) t (alarm P R a b init K) := by
  intro z r c e
  refine same_alarm ha ⟨fun u _ i => ?_,fun u hu hr i => ?_⟩
  · by_cases h : u = t
    · subst u;rw [update_self,update_self];rfl
    rw [update_of_ne h,update_of_ne h]
  have h : u ≠ t := by rintro rfl;exact ht.elim (· hr) (not_le_of_gt hu)
  rw [update_of_ne h,update_of_ne h]

theorem timed : Chance.past b (alarm (N := N) P R a b init K) := by
  intro z w h
  apply propext
  refine exists_congr fun t => and_congr_right fun _ => and_congr_right fun hb =>
    and_congr_right fun _ => ?_
  exact iff_of_eq (congrArg _ (seen P _ _ t (fun i hi => h i (hi.trans hb))))

end Noise
end Competing
