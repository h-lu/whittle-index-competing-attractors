module
public import Solutions.Escape.Channel

/-! A register with gain at least two in the linear range whose
other receivers have strict negative margins cannot persist at a sink. -/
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

structure Spike (R : Scene C.layout w δ ε θ v q) (x : Space C.n) (s : ℕ) (g : X) : Prop where
  sink : R.Sink x
  sole : R.Sole s
  late : lateMark C.n w ≤ s
  other : g ≠ C.fire
  gain : (2:ℝ) ≤ C.coef g g false
  openGate : ∀ t, t ≡ s [MOD period C.n] → s ≤ t → ∀ i, C.group i = g →
    R.pre x (t+period C.n) i ∈ Set.Icc (0:ℝ) (3/4)
  protectedGate : ∀ t, t ≡ s [MOD period C.n] → s ≤ t → ∀ i, C.group i ≠ g →
    C.coef g (C.group i) false = 0 ∨ R.pre x (t+period C.n) i ≤ -1/10


namespace Spike
variable (h : R.Spike x s g) (ha : C.Response a)
  (hp : R.Shifted x (s+period C.n+slot (C.first g).succ) ((δ:ℝ)/2) e y)
include h ha hp

theorem effect (he : t ≡ s [MOD period C.n]) (hl : s ≤ t) (i) :
    R.B.raw i (y (t+period C.n+slot i.succ)) = R.pre x (t+period C.n) i +
      (C.send (R.sample y t) i false - C.send (R.row x t) i false) +
      (if t+period C.n+slot i.succ = s+period C.n+slot (C.first g).succ then e else 0) / w := by
  have ht := (R.live_iff he).mpr h.sole.1
  have hh := h.sink.pattern ha hp (by have := h.late;omega)
  refine hp.difference hh ⟨ht,fun u hu => (h.sole.2 u hu).trans he.symm⟩ (h.late.trans hl) ?_ ?_ _
  · exact (R.mark_eq ha hp.source he).trans (h.sink.one ha h.sole.1)
  exact (R.mark_eq ha hp.source (t := t) (by simp [Nat.ModEq])).trans
    (R.mark_eq ha hp.source Nat.ModEq.rfl).symm

omit h ha in
theorem initial : R.sample y s = R.row x s := by
  funext i
  have h₁ := slot_lt i.succ
  have h₂ : s+slot i.succ < s+period C.n+slot (C.first g).succ := by unfold period;omega
  change R.B.z i (y _) = _
  rw [hp.prior h₂];rfl

theorem isolated (he : t ≡ s [MOD period C.n]) (hl : s ≤ t)
    (hu : C.confined g (R.sample y t) (R.row x t)) :
    C.confined g (R.sample y (t+period C.n)) (R.row x (t+period C.n)) := by
  intro i hi
  change read (R.B.raw i (y _)) = read (R.pre x (t+period C.n) i)
  rcases h.protectedGate _ he hl i hi with h₀|h₀
  · have hn : t+period C.n+slot i.succ ≠ s+period C.n+slot (C.first g).succ := by
      intro hk
      have hm := (shrink (he.add_right (period C.n))).add_left_cancel
        (show t+period C.n+slot i.succ ≡ s+period C.n+slot (C.first g).succ [MOD half C.n]
          by rw [hk])
      have hs := (increasing C.n).injective (hm.eq_of_lt_of_lt (slot_lt _) (slot_lt _))
      have hj : i = C.first g := Fin.succ_injective _ hs
      exact hi (hj ▸ C.first_group g)
    rw [h.effect ha hp he hl,hu.signal_diff,h₀,Rat.cast_zero,zero_mul,ite_eq_right hn,zero_div,add_zero,add_zero]
  rw [read_zero (by linarith only [h₀,(abs_lt.mp (hp.gate_near (t+period C.n) i)).2]),
    read_zero (by linarith)]

theorem increase (he : t ≡ s [MOD period C.n]) (hl : s ≤ t)
    (i) (hi : C.group i = g) :
    C.send (R.sample y t) i false - C.send (R.row x t) i false +
      (if t+period C.n+slot i.succ = s+period C.n+slot (C.first g).succ then e else 0) / w ≤
      R.sample y (t+period C.n) i - R.row x (t+period C.n) i := by
  obtain ⟨h₁,h₂⟩ := h.openGate _ he hl i hi
  have h₃ : R.B.raw i (y (t+period C.n+slot i.succ)) ≤ 1 := by
    linarith only [h₂,(abs_lt.mp (hp.gate_near (t+period C.n) i)).2]
  have h₄ : R.B.raw i (y (t+period C.n+slot i.succ)) ≤ R.sample y (t+period C.n) i :=
    le_min h₃ (le_max_left ..)
  rw [R.reads,read_of_mem ⟨h₁,by linarith⟩]
  linarith only [h.effect ha hp he hl i,h₄]

end Spike
end
end Scene
end Competing.Calendar
