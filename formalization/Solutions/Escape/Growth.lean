module
public import Solutions.Escape.Spike

/-! Uniform closeness for all future dates is incompatible with
indefinite growth of the total over the physical copies. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Competing.Memory Function
namespace Competing.Calendar
variable {n t s r j : ℕ} {P : Layout n} {w δ ε : ℚ} {θ : Trim n} {v : Values n} {q : ℝ}

namespace Scene
variable {R : Scene P w δ ε θ v q} {x : Space n} {y : ℕ → ℝ} {k : ℕ} {e r₀ : ℝ}

section
variable {X : Type} [Fintype X] {C : Circuit X} {a g : X}
  {θ : Trim C.n} {v : Values C.n} {x u : Space C.n} {i : Fin C.n}
  {R : Scene C.layout w δ ε θ v q}

namespace Spike
variable (h : R.Spike x s g) (ha : C.Response a)
  (hp : R.Shifted x (s+period C.n+slot (C.first g).succ) ((δ:ℝ)/2) e y)
include h ha hp

theorem expand (he : t ≡ s [MOD period C.n]) (hl : s ≤ t)
    (hu : C.confined g (R.sample y t) (R.row x t)) :
    C.coef g g false * C.diffTotal g (R.sample y t) (R.row x t) +
      (if t = s then e else 0)/w ≤
    C.diffTotal g (R.sample y (t+period C.n)) (R.row x (t+period C.n)) := by
  rw [← hu.total h.other]
  let bonus (i : Fin C.n) : ℝ :=
    (if t+period C.n+slot i.succ = s+period C.n+slot (C.first g).succ then e else 0) / w
  have hb (i : Fin C.n) (_ : i ∈ C.pool g) : 0 ≤ bonus i := by
    unfold bonus
    exact div_nonneg (by split <;> first | exact hp.positive.le | exact le_rfl) R.tuned.room.real.le
  have hu' : (if t = s then e else 0)/(w:ℝ) ≤ ∑ i ∈ C.pool g, bonus i := by
    split
    · subst t
      simpa [bonus] using single_le_sum hb (C.mem_pool.mpr (C.first_group g))
    rw [zero_div];exact sum_nonneg hb
  refine (add_le_add (le_refl _) hu').trans ?_
  rw [← sum_add_distrib]
  exact sum_le_sum fun i hi => h.increase ha hp he hl i (C.mem_pool.mp hi)

theorem impossible : False := by
  let d (j : ℕ) := s + j*period C.n
  have step (j) : d (j+1) = d j + period C.n := by simp [d,add_mul,add_assoc]
  have he (j) : d j ≡ s [MOD period C.n] := by simp [d,Nat.ModEq]
  have hl (j) : s ≤ d j := Nat.le_add_right ..
  have hu (j) : C.confined g (R.sample y (d j)) (R.row x (d j)) := by
    induction j with
    | zero => simp [Circuit.confined,d,initial hp]
    | succ j ih => rw [step]; exact h.isolated ha hp (he _) (hl _) ih
  let f (j) := C.diffTotal g (R.sample y (d j)) (R.row x (d j))
  have hr (j) : C.coef g g false * f j + (if d j = s then e else 0)/w ≤ f (j+1) := by
    unfold f
    rw [step]
    exact h.expand ha hp (he j) (hl j) (hu j)
  refine Circuit.bounded_growth (f := f) (b := C.number g) h.gain ?_ ?_ ?_
  · intro j
    have he' (i : Fin C.n) (_ : i ∈ C.pool g) :
        R.sample y (d j) i - R.row x (d j) i ≤ 1 :=
      (sub_le_self _ (R.row_unit x (d j) i).1).trans (read_le _).2
    simpa [f,Circuit.diffTotal] using sum_le_sum he'
  · have hf : f 0 = 0 := by simp [f,Circuit.diffTotal,d,initial hp]
    have ht := hr 0
    rw [hf,mul_zero,zero_add,ite_eq_left (by simp [d] : d 0 = s)] at ht
    exact (div_pos hp.positive R.tuned.room.real).trans_le ht
  intro j
  exact (le_add_of_nonneg_right (div_nonneg (by split <;> first | exact hp.positive.le | exact le_rfl)
    R.tuned.room.real.le)).trans (hr j)

omit hp in
theorem excluded : False := by
  obtain ⟨e,y,hp'⟩ := shake h.sink.1 h.sink.2.1 h.sink.2.2
    (show 0 < s+period C.n+slot (C.first g).succ by have := length_pos C.n;omega)
    (show 0 < (δ:ℝ)/2 by linarith [R.delta])
  exact h.impossible ha hp'

end Spike
end
end Scene
end Competing.Calendar
