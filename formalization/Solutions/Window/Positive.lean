module
public import Solutions.Window.Sign

/-! At any positive activation every possibly responsive sender
has the correct sign. Indeed a conflicting ordinary source would
force inhibition larger than the whole possible perturbation. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset
namespace Competing.Calendar
variable {n t u a b s m : ℕ} {k : Step n} {c β κ τ : ℝ}
  {B : Board n} {v y : ℕ → ℝ}

def margin (n m : ℕ) := settle n m + 4*span n

theorem preceding (ht : span n ≤ t) (u) :
    ∃ r, t-span n ≤ r ∧ r < t ∧ r ≡ u [MOD period n] := by
  have hw : period n ≤ span n := by unfold span;omega
  have hp := length_pos n
  let d := (t-1-u%period n + period n) % period n
  have hd : d < period n := Nat.mod_lt _ hp
  have hd' : t-1 ≡ d + u [MOD period n] := by
    have h0 : d ≡ t-1-u%period n + period n [MOD period n] := Nat.mod_modEq ..
    apply Nat.ModEq.symm
    refine (h0.add (Nat.mod_modEq ..).symm).trans ?_
    have h1 := Nat.mod_lt u hp
    rw [show t-1-u%period n + period n + u%period n = t-1 + period n by omega]
    simp [Nat.ModEq]
  refine ⟨t-1-d,by omega,by omega,?_⟩
  exact Nat.ModEq.rfl.add_left_cancel (a := d) (by rw [Nat.add_sub_of_le (by omega)];exact hd')

namespace Track
variable (h : Track B v y a b c β κ) (f : Stable B κ τ m)
include h f

theorem nearby {r} (hr : a + settle n m ≤ r) (hb : r ≤ b) (hv : τ ≤ v r)
    (ht : r ≤ t + 120*span n) (hu : t ≤ r + 120*span n) (hs : t ≤ b)
    (hp : t ≡ r [MOD period n]) : |v t-v r| ≤ 1/50000000 := by
  rcases le_total t r with hl|hl
  · exact h.stable_forward f hr hb hv ht hu hl hb (Nat.le_add_right ..) Nat.ModEq.rfl hp
  rw [abs_sub_comm]
  exact h.stable_forward f hr hb hv (by omega) (by omega) hl hs hu (shrink hp) hp.symm

theorem recent (hu : a + settle n m ≤ u) (ht : a + margin n m ≤ t)
    (hb : t ≤ b) (ht' : u < t) (hn : t ≤ u + 2*span n)
    (hv : 14/100 < v u) (hd : strong n t u) : 1/10000 ≤ B.loss v t := by
  unfold margin at ht
  obtain ⟨r,hr,hr',hh⟩ := preceding (by omega : span n ≤ t) u
  have hc := h.nearby f hu (by omega) (by linarith [h.threshold f])
    (by omega) (by omega) (by omega) hh
  have hl := h.valid.strong_loss (by omega) (h.history (by omega) hb)
    hr hr' (hd.of_mod Nat.ModEq.rfl hh)
  linarith [(abs_le.mp hc).1]

theorem no_conflict (ht : a + margin n m ≤ t) (hb : t ≤ b) (hv : 0 < v t)
    (hu : a + settle n m ≤ u) (ht' : u < t) (hn : t ≤ u + 2*span n)
    (hu' : 14/100 < v u) : ¬ strong n t u := by
  intro hd
  have hl := h.recent f hu ht hb ht' hn hu' hd
  have hh : a + burn n m + span n ≤ t := by unfold margin settle at ht;omega
  have hs := h.upper (by omega) hb hv
  have he := h.error_small f
  have hw := window_le n
  by_cases hz : τ ≤ v t
  · have hi := h.isolated f.fine hh hb (by omega) hz
    have hc := (h.small f).1
    unfold Board.tol at hc
    linarith [h.nonneg]
  have hp : mean n v t ≤ τ := by
    refine mean_le (by omega) fun r hr => le_of_not_ge fun h' => ?_
    have hm := hr.near'
    have hr' := hr.lt
    have hh' : u ≡ r [MOD half n] := h.paired f.fine
      (by unfold settle at hu;omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by linarith [h.threshold f]) h'
    exact hd.1 (hh'.trans (shrink hr.same)).symm
  linarith [h.threshold f]

theorem sign (safe : B.Safe) (ht : a + margin n m ≤ t) (hb : t ≤ b) (hv : 0 < v t)
    (hy : 81/10 ≤ y (back t k)) (l) : 0 ≤ B.W.slope l k := by
  have hm : a + settle n m + 4*span n ≤ t := by unfold margin at ht;omega
  have hk := back_bounds t k (by omega)
  obtain ⟨j,i,hj,hu⟩ := h.high f (by omega) (by omega) hy
  have h1 := back_bounds (back t k) j (by omega)
  have hr := reached (k := j) (by omega : span n ≤ back t k)
  rw [hj] at hr
  by_cases he : t ≡ back (back t k) j [MOD half n]
  · exact Board.aligned_marker h.valid safe (by omega) hr he
  have hh := h.no_conflict f ht hb hv (by omega) (by omega) (by omega) hu
  exact Board.aligned_weak h.valid safe (by omega) hr (of_not_not fun hw => hh ⟨he,hw⟩)

theorem passive_nonneg (safe : B.Safe) (ht : a + margin n m ≤ t)
    (hb : t ≤ b) (hv : 0 < v t) : 0 ≤ B.passive y t := by
  refine sum_nonneg fun k _ => le_of_not_gt fun hn => ?_
  obtain ⟨hy,l,hl⟩ := Board.negative h.valid safe hn
  exact hl.not_ge (h.sign f safe ht hb hv hy l)

theorem positive (safe : B.Safe) (ht : a + margin n m ≤ t)
    (hb : t ≤ b) (hv : 0 < v t) :
    v t + B.loss v t ≤ (1+2*(B.δ:ℝ))*mean n v t - (B.δ:ℝ) + β + κ := by
  have ha : a + span n ≤ t := by unfold margin at ht;omega
  have hd := (abs_le.mp (h.delay t ha hb)).1
  unfold Board.base at hd
  linarith [h.active (by omega) hb hv,h.passive_nonneg f safe ht hb hv]

end Track
end Competing.Calendar
