module
public import Solutions.Escape.Amplify

/-! Only a single full marker, or none at all, is possible on an
orbit from which every zero-action successor is recurrent. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Competing.Memory Function
namespace Competing.Calendar
variable {n t s r j : ℕ} {P : Layout n} {w δ ε : ℚ} {θ : Trim n} {v : Values n} {q : ℝ}

namespace Scene
variable {R : Scene P w δ ε θ v q} {x : Space n} {y : ℕ → ℝ} {k : ℕ} {e r₀ : ℝ}

def Sink (R : Scene P w δ ε θ v q) (x : Space n) : Prop :=
  x ∈ R.S ∧ R.D.finiteChain q ∧ R.D.Terminal q x

namespace Sink
variable {X : Type} [Fintype X] {C : Circuit X} {a : X}
  {θ : Trim C.n} {v : Values C.n} {x u : Space C.n} {i : Fin C.n}
  {R : Scene C.layout w δ ε θ v q}

variable (h : R.Sink x)
include h

theorem not_middle (ha : C.Response a) (hh : R.Live t) : R.mark t ≠ middle δ R.β := by
  intro hm
  obtain ⟨k,hk,he⟩ := lateDate C.n t (steady C.n)
  have h₁ : span C.n ≤ k := by unfold steady margin at hk;omega
  obtain ⟨e,y,hp⟩ := shake h.1 h.2.1 h.2.2 ((span_pos C.n).trans_le h₁)
    (by norm_num : (0:ℝ) < 1/10)
  refine gap_extinct (b := R.mark t) (z := amount y) h₁ R.delta hp.positive
    (fun _ => (read_le _).2) ?_ ?_ ?_
  · intro s hs hs'
    rw [amount,hp.prior hs];exact R.mark_eq ha h.1 (hs'.trans he)
  · intro s _ hs
    have ht := (R.live_iff (hs.trans he)).mpr hh x h.1
    linarith only [ht,(abs_lt.mp (hp.activation s)).1]
  intro s hs hs'
  have ht := (R.live_iff (hs'.trans he)).mpr hh x h.1
  have hl := hp.ceiling (hk.trans hs)
    (by linarith only [ht,(abs_lt.mp (hp.activation s)).1])
  rw [middle,eq_div_iff (by linarith [R.delta])] at hm
  linarith only [hl,hm]

theorem one (ha : C.Response a) (hh : R.Live t) : R.mark t = 1 := by
  have he := R.levels ha t
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at he
  exact (he.resolve_left (R.mark_live.mp hh).ne').resolve_left (h.not_middle ha hh)

end Sink
end Scene

theorem pair_cases (he : t ≡ s [MOD half n]) :
    t ≡ s [MOD period n] ∨ t ≡ s+half n [MOD period n] := by
  let a := t % period n
  let b := s % period n
  have h₁ : a < 2*half n := Nat.mod_lt _ (length_pos _)
  have h₂ : b < 2*half n := Nat.mod_lt _ (length_pos _)
  have hh := (shrink (Nat.mod_modEq t (period n))).trans
    (he.trans (shrink (Nat.mod_modEq s (period n))).symm)
  have h₃ : a = b ∨ a = b+half n ∨ b = a+half n := by
    have ha : a ≡ b [MOD half n] := hh
    rcases le_total a b with h|h
    · obtain ⟨j,hj⟩ := (Nat.modEq_iff_dvd' h).mp ha
      have hj' : j < 2 := Nat.lt_of_mul_lt_mul_left (by omega : half n*j < half n*2)
      interval_cases j <;> simp at hj <;> omega
    obtain ⟨j,hj⟩ := (Nat.modEq_iff_dvd' h).mp ha.symm
    have hj' : j < 2 := Nat.lt_of_mul_lt_mul_left (by omega : half n*j < half n*2)
    interval_cases j <;> simp at hj <;> omega
  rcases h₃ with h|h|h
  · exact Or.inl h
  · exact Or.inr ((Nat.mod_modEq ..).symm.trans (by
      change a ≡ _ [MOD period n];rw [h];exact (Nat.mod_modEq ..).add_right _))
  right
  have ht : s ≡ t+half n [MOD period n] := (Nat.mod_modEq ..).symm.trans (by
    change b ≡ _ [MOD period n];rw [h];exact (Nat.mod_modEq ..).add_right _)
  exact (pair_wrap n t).symm.trans (ht.symm.add_right _)

namespace Logic.Table
open Gate
variable {Y : Type} [Fintype Y] {U : Table Y} {θ : Trim U.circuit.n} {v : Values U.circuit.n}
  {R : Scene U.circuit.layout w δ ε θ v q} {x : Space U.circuit.n}

theorem single (h : R.Sink x) (ht : R.Live t) (hs : R.Live s) : s ≡ t [MOD period U.circuit.n] := by
  rcases pair_cases (R.paired hs ht) with he|he
  · exact he
  have hu := (R.live_iff he).mp hs
  obtain ⟨p,_,hp,hp'⟩ := power_level R (R.side ht)
  obtain ⟨r,_,hr,hr'⟩ := power_level R (R.side hu)
  exact (exclude R ht h.1 h.1 ((hp' x h.1).trans (hp (h.one U.response ht)))
    ((hr' x h.1).trans (hr (h.one U.response hu)))).elim

end Logic.Table
end Competing.Calendar
