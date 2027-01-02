module
public import Solutions.Attempt.Shift
public import Solutions.Island.Windows

/-! The phase and the starting date drop out of the finite probability. Shift to the first observation in the test, extending the film without changing the event. -/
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

open Calendar Island
variable {n : ℕ}
local notation "R₀" => Colony.residue n d

theorem next (n d a : ℕ) :
    ∃ s, a ≤ s ∧ Colony.residue n d s ∧ ∀ t, a ≤ t → Colony.residue n d t → s ≤ t := by
  obtain ⟨t,ht,_,hh⟩ := next_date n d a
  have hp : ∃ t, a ≤ t ∧ Colony.residue n d t := ⟨t,ht,hh⟩
  exact ⟨Nat.find hp,(Nat.find_spec hp).1,(Nat.find_spec hp).2,fun u hu hr => Nat.find_min' hp ⟨hu,hr⟩⟩

theorem advance_iff (hl : period n ∣ l) (hs : a ≤ s)
    (hf : ∀ t, a ≤ t → R₀ t → s ≤ t) :
    alarm P R₀ a (a+l) init K z ↔ alarm P R₀ s (s+l) init K z := by
  have he : policy (m := m) (p := p) (N := N) R₀ a init K = policy R₀ s init K := by
    funext t x i
    unfold policy
    split
    next hv => simp only [show (t<a) = (t<s) from propext (by
      constructor
      · omega
      exact fun h => lt_of_not_ge fun ht => h.not_ge (hf _ ht hv.1))]
    rfl
  unfold Noise.alarm
  rw [he]
  constructor
  · rintro ⟨t,ht,hu,hr,hx⟩
    exact ⟨t,hf _ ht hr,by omega,hr,hx⟩
  rintro ⟨t,ht,hu,hr,hx⟩
  refine ⟨t,by omega,?_,hr,hx⟩
  by_contra! hn
  have hm : t-l ≡ t [MOD period n] :=
    (Nat.modEq_iff_dvd' (Nat.sub_le t l)).mpr (by rw [show t-(t-l) = l by omega];exact hl)
  have := hf (t-l) (by omega) (hm.trans hr)
  omega

theorem prob_shift (h : P.Admissible) (ha : p+2 ≤ a)
    (hw : a ≡ 0 [MOD period n]) (hs : a ≤ s) (hl : period n ∣ l)
    (ht : s+l ≤ u) :
    (reel h N u).pr (alarm P R₀ s (s+l) init K) =
    (reel h N (a+l)).pr (alarm P (Colony.residue n 0) a (a+l) init K) := by
  obtain ⟨t,hts,htr,hm⟩ := next n d s
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (hs.trans hts)
  rw [Nat.add_comm] at hk
  have hc : k ≡ d [MOD period n] := by
    have hx := (Nat.ModEq.refl k).add hw
    rw [add_zero,← hk] at hx
    exact hx.symm.trans htr
  have hr (r) : R₀ (k+r) ↔ Colony.residue n 0 r := by
    constructor
    · intro h'
      exact Nat.ModEq.add_left_cancel' k (by rw [add_zero];exact h'.trans hc.symm)
    intro h'
    have hv := hc.add h'
    rwa [add_zero] at hv
  have he : (reel h N u).pr (alarm P R₀ s (s+l) init K) =
      (reel h N (u+t+l)).pr (alarm P R₀ s (s+l) init K) := by
    rw [Chance.pr,Chance.pr,observe h (timed.comp _) ht,observe h (timed.comp _) (by omega : s+l ≤ u+t+l)]
  rw [he,Chance.iff _ (fun z => advance_iff hl hts hm (z := z)),hk,add_assoc k a l]
  exact translated h ha hr (by omega)

end Attempt
end Competing
