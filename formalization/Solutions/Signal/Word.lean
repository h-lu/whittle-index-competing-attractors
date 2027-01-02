module
public import Solutions.Signal.Kernel

/-! For every word and age, the calibrated slot row is the sum of the delayed read tests through the last surviving bit. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Function
open scoped Classical
namespace Competing

open Memory Memory.Node Colony
open Empirical Calibration
namespace Signal
variable {m p n : ℕ} {P : Plan m p} {A : Hardware m p}
variable {v : V (size m p)} {b : Budget} {t : ℕ}

open Mass

theorem slot_row (A : Hardware m p) (F : Screen m) (t : ℕ) (a u : Bool) (w : Word p)
    (j : Age p) :
    F.row A.ρ a t (Node.slot u w j) =
      F.bit a t * Memory.centered (Node.slot u w j : Node m p) +
        ∑ k : Age p, F.bit a (t+(k.val+1)) * late A k (Node.slot u w j) := by
  let f := fun r : ℕ => F.bit a (t+r) *
    (A.ρ^r * A.roll r Memory.centered (Node.slot u w j))
  let g := fun i : Age p => F.weight A.ρ a t j.val i * halfBit i w
  have hf : ∑ r ∈ range (p+2), f r =
      F.bit a t * Memory.centered (Node.slot u w j : Node m p) +
        ∑ k : Age p, F.bit a (t+(k.val+1)) * late A k (Node.slot u w j) := by
    rw [sum_range_succ',← Fin.sum_univ_eq_sum_range]
    have he : f 0 = F.bit a t * Memory.centered (Node.slot u w j : Node m p) := by
      simp [f,Hardware.roll]
    rw [add_comm,he];rfl
  rw [← hf]
  change ∑ i, g i = _
  have hl : (∑ i, g i) = ∑ i ∈ univ.filter (fun i : Age p => j.val ≤ i.val), g i := by
    symm
    refine sum_subset (filter_subset ..) fun i hi hh => ?_
    have he : ¬j.val ≤ i.val := fun h => hh (mem_filter.mpr ⟨hi,h⟩)
    simp only [g,Screen.weight,ite_eq_right he,zero_mul]
  have hr : ∑ r ∈ range (p+2), f r = ∑ r ∈ range (p+1-j.val), f r := by
    symm
    refine sum_subset (range_mono (by omega)) fun i _ hh => ?_
    simp only [mem_range] at hh
    simp [f,A.roll_end u w j i (by omega),coin_zero]
  rw [hl,hr]
  symm
  have he (r) (hr : r ∈ range (p+1-j.val)) : j.val+r < p+1 := by
    have := mem_range.mp hr;omega
  refine sum_bij (fun r hr => (⟨j.val+r,he r hr⟩ : Age p)) ?_ ?_ ?_ ?_
  · intro r hr;exact mem_filter.mpr ⟨mem_univ _,Nat.le_add_right _ _⟩
  · intro r _ s _ eq;exact Nat.add_left_cancel (congrArg Fin.val eq)
  · intro i hi
    have := (mem_filter.mp hi).2
    exact ⟨i.val-j.val,mem_range.mpr (by omega),Fin.ext (by dsimp;omega)⟩
  intro r hr
  dsimp only [f,g,Screen.weight]
  rw [A.roll_position,dite_eq_left (he r hr),ite_eq_left (Nat.le_add_right _ _),
    Nat.add_sub_cancel_left]
  change _ * (_ * halfBit _ w) = _
  ring

theorem spare_late (h : A.Legal) {u} (hb : A.Balanced u) (k : Age p) :
    late A k spare = 0 := by
  rw [late,A.roll_spare]
  change A.ρ^(k.val+1) * A.fair (readBit k - fun _ => 1/2) = _
  rw [map_sub,prob_const h.extra,hb.fair,sub_self,mul_zero]

theorem pool_late (A : Hardware m p) (k : Age p) (u : Bool) : late A k (pool u) = 0 := by
  rw [late,A.roll_succ,Hardware.go,A.roll_pool,coin_zero,mul_zero]

theorem ctrl_late (h : (P.Admissible)) (k : Age p) (i : Ctrl m) :
    late P.device k (ctrl i) = if ref i then 0 else P.ρ^(k.val+1)*P.excess k := by
  rw [late,Hardware.roll_controller,Hardware.word,push_apply]
  change P.ρ^(k.val+1) * P.device.birth i (ref i) (readBit k - fun _ => 1/2) = _
  rw [map_sub,prob_const (h.legal.prob ..),h.balanced.means]
  split <;> ring

end Signal
end Competing
