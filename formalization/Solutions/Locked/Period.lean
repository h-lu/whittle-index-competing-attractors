module
public import Solutions.Locked.Site

/-! Distinctness of phases and least period. Equal states would have
equal future marker indicators, so exactly the same phase. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Competing.Memory
open scoped Classical
namespace Competing.Calendar
variable {n t u : ℕ}

theorem long (n) : 1 < period n := by have := half_pos n;unfold period;omega

theorem complete (n t : ℕ) : ∃ r, r < period n ∧ t+r ≡ 0 [MOD period n] := by
  have ht := Nat.mod_lt t (length_pos n)
  refine ⟨(period n-t%period n)%period n,Nat.mod_lt _ (length_pos n),?_⟩
  refine ((Nat.mod_modEq t (period n)).symm.add (Nat.mod_modEq ..)).trans ?_
  rw [Nat.add_sub_of_le ht.le]
  exact Nat.modEq_zero_iff_dvd.mpr (dvd_refl _)

theorem phase (n t u : ℕ) : ∃ r, r < period n ∧ t+r ≡ u [MOD period n] := by
  obtain ⟨r,_,hr⟩ := complete n t
  refine ⟨(r+u)%period n,Nat.mod_lt _ (length_pos n),?_⟩
  refine ((Nat.mod_modEq ..).add_left t).trans ?_
  rw [← add_assoc]
  simpa using hr.add_right u

variable {x : Fin n → ℝ} {P : Layout n} {w δ ε : ℚ} {θ : Trim n} {q : ℝ}
namespace Cycle
variable (h : Cycle P w δ ε θ q x)
include h

theorem full_read (t) :
    read (-((P.board w δ).apparatus ε θ).y q (orbit P w δ ε θ q x t)) = full n t := by
  rw [h.measured]
  exact h.scalar.active _

theorem phase_eq (he : orbit P w δ ε θ q x t = orbit P w δ ε θ q x u) :
    t ≡ u [MOD period n] := by
  obtain ⟨r,_,hr⟩ := complete n t
  have hv : orbit P w δ ε θ q x (t+r) = orbit P w δ ε θ q x (u+r) := by
    rw [← h.iterate 0 t r,← h.iterate 0 u r,he]
  have hm : full n (u+r) = 1 := by
    rw [← h.full_read (u+r),← hv,h.full_read,full,ite_eq_left hr]
  have hu : u+r ≡ 0 [MOD period n] := by
    by_contra hn
    rw [full,ite_eq_right hn] at hm
    exact zero_ne_one hm
  exact Nat.ModEq.rfl.add_right_cancel (hr.trans hu.symm)

theorem distinct (t) :
    Set.InjOn (fun r => orbit P w δ ε θ q x (t+r)) (↑(range (period n))) := by
  intro i hi j hj he
  exact (Nat.ModEq.rfl.add_left_cancel (h.phase_eq he)).eq_of_lt_of_lt
    (mem_range.mp hi) (mem_range.mp hj)

theorem period_exact (v : Values n) (t) :
    (((P.board w δ).apparatus ε θ).arm v).real.period q (orbit P w δ ε θ q x t) (period n) := by
  refine ⟨h.simplex t,length_pos n,?_,?_⟩
  · rw [h.iterate v t]
    exact h.periodic (by simp [Nat.ModEq])
  intro r hr hl he
  rw [h.iterate v t] at he
  exact hr.ne' ((h.distinct t (mem_range.mpr hl) (mem_range.mpr (length_pos n)))
    (by dsimp only;rw [Nat.add_zero];exact he))

theorem sites (v : Values n) (t) :
    (((P.board w δ).apparatus ε θ).arm v).real.sites q (orbit P w δ ε θ q x t) (period n) =
      (range (period n)).image (orbit P w δ ε θ q x) := by
  ext z
  simp only [Arm.sites,mem_image,mem_range,h.iterate v]
  constructor
  · rintro ⟨i,hi,rfl⟩
    exact ⟨_,Nat.mod_lt _ (length_pos n),h.periodic (Nat.mod_modEq ..)⟩
  rintro ⟨i,hi,rfl⟩
  obtain ⟨r,hr,he⟩ := phase n t i
  exact ⟨r,hr,h.periodic he⟩

theorem count : ((range (period n)).image (orbit P w δ ε θ q x)).card = period n := by
  rw [card_image_of_injOn,card_range]
  simpa using h.distinct 0

theorem different (v : Values n) (t) (z : Space n) :
    (((P.board w δ).apparatus ε θ).arm v).real.sites q (orbit P w δ ε θ q x t) (period n) ≠ {z} := by
  intro he
  have hc := congrArg Finset.card he
  rw [h.sites,h.count,card_singleton] at hc
  exact (long n).ne' hc

end Cycle
end Competing.Calendar
