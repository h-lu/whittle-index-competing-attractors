module
public import Solutions.Assembly.Pipeline

/-! Exact recurrent components of the work update. Surjectivity
lets us read every layer from an earlier configuration. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Function
open scoped Classical
namespace Competing.Calendar.Assembly
open Machine
variable {I : Type} {v u p a b : ℝ}
open Logic
namespace Spec
open Wire Line
variable [Fintype I] {S : Spec I} {n : ℕ} {F : V n → V n} {T : Set (V n)}
  {r : V n → Wire S → ℝ} {x : V n} {c : ℝ}

structure Loop (S : Spec I) (F : V n → V n) (T : Set (V n)) (r : V n → Wire S → ℝ)
    (p c : ℝ) : Prop where
  comp : Component F T
  cont : ∀ i, Continuous fun x => r x i
  unit : ∀ x ∈ T, ∀ i, U (r x i)
  step : ∀ x ∈ T, ∀ i, r (F x) i = gate p (eval (r x) (active p) c (S.row i))
  power : Power p
  tape : U c

namespace Loop
variable (H : S.Loop F T r p c)
include H

theorem prev (hx : x ∈ T) (k : ℕ) : ∃ y ∈ T, F^[k] y = x := by
  induction k generalizing x with
  | zero => exact ⟨x,hx,rfl⟩
  | succ k ih =>
    obtain ⟨v,hv,rfl⟩ := H.comp.onto hx
    obtain ⟨y,hy,rfl⟩ := ih hv
    exact ⟨y,hy,iterate_succ_apply' ..⟩

theorem stream (hx : x ∈ T) :
    S.Stream (fun k => r (F^[k] x)) p (fun _ => active p) (fun _ => c) := by
  intro k i
  simp only [iterate_succ_apply']
  exact H.step _ (H.comp.maps.iterate k hx) _

theorem pinning (i : Wire S) {v}
    (h : ∀ x ∈ T, gate p (eval (r x) (active p) c (S.row i)) = v) :
    ∀ x ∈ T, r x i = v := by
  intro x hx
  obtain ⟨y,hy,rfl⟩ := H.comp.onto hx
  rw [H.step y hy,h y hy]

theorem ready : ∀ x ∈ T, r x (sync .ready) = active p := by
  apply H.pinning
  intro y _
  rw [row,syncRow,at_start]
  by_cases hp : p = 1
  · rw [hp,active_one,gate_one,uo.read]
  rw [H.power.off hp,gate_off H.power.unit.2 le_rfl]

theorem quiet (i : Sync) (hi : i ≠ .ready) : ∀ x ∈ T, r x (sync i) = 0 := by
  have p' := H.power.unit.2
  have h₀ : ∀ x ∈ T, r x (sync .rise) = 0 :=
    H.pinning _ fun y hy => by simp [row,syncRow,H.ready y hy,gate_off p']
  have h₁ : ∀ x ∈ T, r x (sync .once) = 0 :=
    H.pinning _ fun y hy => by simp [row,syncRow,h₀ y hy,gate_off p']
  have h₂ : ∀ x ∈ T, r x (sync .twice) = 0 :=
    H.pinning _ fun y hy => by simp [row,syncRow,h₁ y hy,gate_off p']
  have h₃ : ∀ x ∈ T, r x (sync .spread) = 0 :=
    H.pinning _ fun y hy => by simp [row,syncRow,h₀ y hy,h₁ y hy,h₂ y hy,gate_off p']
  have h₄ : ∀ x ∈ T, r x (sync .middle) = 0 :=
    H.pinning _ fun y hy => by simp [row,syncRow,h₁ y hy,gate_off p']
  apply H.pinning
  intro y hy
  cases i <;> simp_all only [ne_eq,not_true_eq_false,H.ready y hy,row,syncRow,at_pin,
    at_start,at_input,at_add,at_sub,sub_self,add_zero] <;>
    apply gate_off p' <;> linarith [H.tape.1]

theorem unloaded (hx : x ∈ T) (i) : eval (r x) (active p) c (S.sourceRow i) = 0 := by
  have h₀ := H.quiet .pulse (by decide) _ hx
  have h₁ := H.quiet .pick (by decide) _ hx
  have h₂ := H.quiet .mask (by decide) _ hx
  cases i with
  | scale | weight => simp [sourceRow,h₀,h₁]
  | data i => rw [sourceRow];cases S.source i <;> simp [h₀,h₂]

theorem return_eq (hx : x ∈ T) (i) :
    r (F^[S.cycles] x) (bank i) = gate p
      (Form.cascade p (r x ∘ bank) S.depth (S.root i)/2) := by
  have h := (H.stream hx).feedback 0 i
  simpa only [zero_add,H.unloaded (H.comp.maps.iterate S.depth hx),add_zero,
    sourceAt,iterate_zero_apply] using h

end Loop
end Spec
end Competing.Calendar.Assembly
