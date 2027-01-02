module
public import Solutions.Assembly.Powered

/-! Both middle injections see an exact unit pulse and an exact
tape value. Selection weights sum to one, including at the endpoints. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Function
open scoped Classical
namespace Competing.Calendar.Assembly
open Machine
variable {I : Type} {v u p a b : ℝ}
namespace Spec
open Wire Line
variable [Fintype I] {S : Spec I} {z : S.Trace} {d t : ℕ → ℝ} {k l : ℕ}
variable {x : Analog}
namespace Powered
variable (H : S.Powered z d t x)
include H

theorem no_pick (h₁ : k ≠ 4) (h₂ : k ≠ 5) : z k (sync .pick) = 0 := by
  by_cases h : k < 6
  · interval_cases k <;> first
      | contradiction
      | rw [H.cold]
      | rw [H.pick,H.cold]
      | rw [H.pick,H.middle,H.cold]
      | rw [H.pick,H.middle,H.once,H.cold]
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 6 ≤ k)
  rw [H.pick,H.middle,H.once,H.no_rise]

theorem picks : z 4 (sync .pick) = d 0 ∧ z 5 (sync .pick) = 1-d 0 := by
  constructor
  · rw [H.pick,H.middle,H.once,H.first_rise]
  rw [H.pick,H.middle,H.once,H.next_rise]

theorem best : ∃ k : ℕ, (k = 4 ∨ k = 5) ∧ 1/2 ≤ z k (sync .pick) := by
  rcases le_total (1/2) (d 0) with h|h
  · exact ⟨4,Or.inl rfl,by rw [H.picks.1];exact h⟩
  exact ⟨5,Or.inr rfl,by rw [H.picks.2];linarith⟩

theorem pair : z 3 (sync .spread) = 1 ∧ z 4 (sync .spread) = 1 := by
  constructor
  · rw [H.spread,H.next_rise,H.once,H.first_rise,H.twice,H.once,H.cold,
      add_zero,sub_add_cancel,uo.read]
  rw [H.spread,H.no_rise 0,H.once,H.next_rise,H.twice,H.once,H.first_rise,
    zero_add,sub_add_cancel,uo.read]

theorem exact_ports (hk : k = 4 ∨ k = 5) :
    z k (sync .pulse) = 1 ∧ z k (sync .pulse)-z k (sync .mask) = x.val := by
  have ht : read (1-x.val) = 1-x.val :=
    read_of_mem ⟨by linarith [x.property.2],by linarith [x.property.1]⟩
  rcases hk with rfl|rfl
  · rw [H.pulse,H.mask,H.pair.1,H.loaded,ht,sub_sub_cancel];exact ⟨rfl,rfl⟩
  rw [H.pulse,H.mask,H.pair.2,H.loaded,ht,sub_sub_cancel];exact ⟨rfl,rfl⟩

theorem idle (hk : 7 ≤ k) (i) : eval (z k) (d k) (t k) (S.sourceRow i) = 0 := by
  have hp : z k (sync .pick) = 0 := H.no_pick (by omega) (by omega)
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hh : z (m+6) (sync .spread) = 0 := by
    rw [H.spread,H.once,H.twice,H.once,H.no_rise (m+2),H.no_rise (m+1),
      H.no_rise m,add_zero,add_zero,uz.read]
  have hw : z (m+7) (sync .pulse) = 0 := by rw [H.pulse,hh]
  have hm : z (m+7) (sync .mask) = 0 := by
    rw [H.mask,hh,H.loaded,read_zero (by linarith [x.property.1] : 0-x.val ≤ 0)]
  cases i with
  | scale | weight => simp [sourceRow,hw,hp]
  | data i => rw [sourceRow];cases S.source i <;> simp [hw,hm]

end Powered
end Spec
end Competing.Calendar.Assembly
