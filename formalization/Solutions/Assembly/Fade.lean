module
public import Solutions.Assembly.Recurrence

/-! The scale and weight must vanish at their maxima. Paired
subtractions then force every represented datum to vanish as well. -/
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

namespace Loop
variable (H : S.Loop F T r p c)
include H

theorem half_back (hx : x ∈ T) {i} (hi : S.root i = .input i) :
    r (F^[S.cycles] x) (bank i) ≤ r x (bank i)/2 := by
  rw [H.return_eq hx,hi]
  have h := Form.cascade_bound (r := r x ∘ bank) H.power.unit.2
    (fun j => H.unit _ hx _) i S.depth
  simp only [comp_apply] at h
  apply le_trans _ (H.unit x hx (bank i)).half.read.le
  exact read_mono (by linarith [H.power.unit.2])

theorem vanishes {i} (hi : S.root i = .input i) (hx : x ∈ T) :
    r x (bank i) = 0 := by
  obtain ⟨u,hu,hm⟩ := H.comp.compact.exists_isMaxOn H.comp.nonempty
    (H.cont (bank i)).continuousOn
  obtain ⟨y,hy,rfl⟩ := H.prev hu S.cycles
  have hl : r y (bank i) ≤ r (F^[S.cycles] y) (bank i) := hm hy
  have ht : r x (bank i) ≤ r (F^[S.cycles] y) (bank i) := hm hx
  linarith [H.half_back hy hi,(H.unit x hx (bank i)).1]

theorem vanish (hx : x ∈ T) (i) : r x (bank i) = 0 := by
  cases i with
  | scale | weight => exact H.vanishes rfl hx
  | data i =>
    obtain ⟨y,hy,rfl⟩ := H.prev hx S.cycles
    rw [H.return_eq hy,root]
    have hs : (r y ∘ bank) .scale = 0 := H.vanishes rfl hy
    have hd : S.depth - 2 + 2 = S.depth := by have := S.depth_size;omega
    have he := Form.cascade_silent H.power.unit.2 hs (.translate (S.logic i)) (S.depth-2)
    rw [hd] at he
    rw [he,zero_div,gate_off H.power.unit.2 le_rfl]

theorem layers (hx : x ∈ T) (k : Fin S.depth) (e : {e // e ∈ S.library}) :
    r x (layer k e) = 0 := by
  obtain ⟨y,hy,rfl⟩ := H.prev hx (k.val+1)
  have he := (H.stream hy).through 0 k.isLt e.property
  have hz : r y ∘ bank = fun _ => 0 := funext (H.vanish hy)
  simpa only [zero_add,link_succ _ k.isLt e.property,sourceAt,iterate_zero_apply,
    hz,Form.cascade_dark H.power.unit.2] using he

theorem shifts (i) (j : Fin S.cycles) : ∀ x ∈ T, r x (Wire.shift i j) = 0 := by
  have hp := H.power.unit.2
  have h₁ : ∀ x ∈ T, r x (replica i) = 0 :=
    H.pinning _ fun y hy => by simp [row,H.vanish hy,gate_off hp]
  have h₂ : ∀ x ∈ T, r x (excess i) = 0 :=
    H.pinning _ fun y hy => by simp [row,H.vanish hy,gate_off hp]
  rcases j with ⟨j,hj⟩
  induction j with
  | zero =>
    apply H.pinning
    intro y hy
    simp [row,h₁ y hy,h₂ y hy,gate_off hp]
  | succ j ih =>
    apply H.pinning
    intro y hy
    simp [row,ih (by omega : j < S.cycles) y hy,gate_off hp]

theorem dark (hx : x ∈ T) (i) (hi : i ≠ sync .ready) : r x i = 0 := by
  have hp := H.power.unit.2
  cases i with
  | sync j => exact H.quiet j (by simpa using hi) x hx
  | bank i => exact H.vanish hx i
  | layer j e => exact H.layers hx j e
  | replica i | excess i =>
    obtain ⟨y,hy,rfl⟩ := H.comp.onto hx
    rw [H.step _ hy]
    simp [row,H.vanish hy,gate_off hp]
  | shift i j => exact H.shifts i j x hx
  | emit i =>
    obtain ⟨y,hy,rfl⟩ := H.comp.onto hx
    rw [H.step _ hy,row,at_collect]
    simp [H.shifts i _ y hy,gate_off hp]

end Loop
end Spec
end Competing.Calendar.Assembly
