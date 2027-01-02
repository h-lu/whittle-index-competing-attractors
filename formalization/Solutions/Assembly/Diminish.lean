module
public import Solutions.Assembly.Shrink

/-! After a bounded transient, every ideal wire is uniformly close to its limiting value. This holds across the free first readings. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Function Filter Topology
open scoped Classical
namespace Competing.Calendar.Assembly
open Machine
variable {I : Type} [Fintype I] {S : Spec I} {k l j : ℕ} {η : ℝ}
namespace Spec
open Wire Line
variable {z : S.Trace} {d t : ℕ → ℝ} {x : Analog}

omit [Fintype I] in
theorem cascade_cont (k : ℕ) (e : Form I) : Continuous fun r => Form.cascade 1 r k e := by
  induction k generalizing e with
  | zero =>
    cases e
    · exact continuous_apply _
    exact continuous_const
  | succ k ih =>
    rw [show (fun r => Form.cascade 1 r (k+1) e) =
      fun r => Calendar.read (Form.pre (Form.cascade 1 r k) e) by ext;simp only [Form.cascade,gate_one]]
    have hr : Continuous Calendar.read := by unfold Calendar.read Memory.clip;fun_prop
    apply hr.comp (f := fun r => Form.pre (Form.cascade 1 r k) e)
    cases e
    · exact ih _
    exact ((continuous_const.mul (ih _)).add (continuous_const.mul (ih _))).add
      (continuous_const.mul (ih _))

namespace Powered
variable (H : S.Powered z d t x)
include H

theorem source_near (hj : j*S.cycles ≤ k) {u} (hu : discount j < u) :
    dist (S.sourceAt z k) (fun _ => (0:ℝ)) < u := by
  rw [dist_pi_lt_iff ((discount_unit j).1.trans_lt hu)]
  intro i
  rw [Real.dist_eq,sourceAt,comp_apply,sub_zero,abs_of_nonneg (H.vector k (bank i)).1]
  exact (H.shrink hj _).trans_lt hu

theorem sample_bound (hj : j*S.cycles ≤ k) (i) :
    S.sample (z k) i ≤ discount j := min_le_of_left_le (H.shrink hj _)

theorem display_bound (hj : j*S.cycles + S.cycles+2 ≤ k) (i) :
    z k (emit i) ≤ S.cycles * discount j := by
  rw [H.window_value (by omega)]
  refine (min_le_right ..).trans (max_le ?_ (mul_nonneg (Nat.cast_nonneg _) (discount_unit j).1))
  have hh := sum_le_sum (s := univ) fun l _ => H.sample_bound
    (show j*S.cycles ≤ k-3-(l : Fin S.cycles).val by omega) i
  simpa using hh

theorem peripheral (hj : j*S.cycles + S.cycles+2 ≤ k) (i) :
    z k (replica i) ≤ discount j ∧ z k (excess i) ≤ discount j ∧
      ∀ l, z k (Wire.shift i l) ≤ discount j := by
  have hs := S.cycles_size
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have ht := H.shrink (by omega : j*S.cycles ≤ k) (.data (S.out i))
  constructor
  · rw [H.eqn,row,at_pin,(H.vector ..).read];exact ht
  constructor
  · rw [H.eqn,row,at_sub,at_pin,at_smul,at_pin]
    refine (min_le_right ..).trans (max_le ?_ (discount_unit j).1)
    push_cast;linarith [(H.vector k (bank .weight)).1]
  intro l
  obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le' (by omega : 2+l.val ≤ k.succ)
  rw [hu,← add_assoc,H.delay_value]
  exact H.sample_bound (by omega) _

end Powered

theorem wire_small (S : Spec I) (he : 0 < η) (i : S.Wire) :
    ∀ᶠ k in atTop, ∀ {z d t x}, S.Powered z d t x → |z k i - (S.rest i:ℝ)| < η := by
  obtain ⟨j,hj⟩ := decay_small (div_pos he (show 0 < (S.cycles:ℝ) by exact_mod_cast S.cycles_pos))
  have hu := (lt_div_iff₀' (show 0 < (S.cycles:ℝ) by exact_mod_cast S.cycles_pos)).mp hj
  have hh := (le_mul_of_one_le_left (discount_unit j).1
    (by exact_mod_cast S.cycles_pos : (1:ℝ) ≤ S.cycles)).trans_lt hu
  by_cases ht : ∃ b, i = sync b
  · obtain ⟨b,rfl⟩ := ht
    filter_upwards [eventually_ge_atTop 7] with k hk
    intro z d t x H
    rw [H.stopped hk,sub_self,abs_zero];exact he
  have hr : (S.rest i:ℝ) = 0 := by simp [rest,show i ≠ sync .ready from fun h => ht ⟨_,h⟩]
  simp only [hr,sub_zero]
  cases i with
  | sync b => exact (ht ⟨b,rfl⟩).elim
  | layer l e =>
    obtain ⟨u,hp,hq⟩ := (Metric.continuousAt_iff (a := fun _ : Slot I => (0:ℝ))).mp
      (cascade_cont (l.val+1) e.val).continuousAt η he
    obtain ⟨m,hm⟩ := decay_small hp
    filter_upwards [eventually_ge_atTop (m*S.cycles+(l.val+1))] with k hk
    intro z d t x H
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' (by omega : l.val+1 ≤ k)
    have hv := hq (H.source_near (by omega : m*S.cycles ≤ k) hm)
    rw [Real.dist_eq,Form.cascade_dark le_rfl,sub_zero] at hv
    rw [H.layer_value];exact hv
  | _ =>
    filter_upwards [eventually_ge_atTop (j*S.cycles+S.cycles+2)] with k hk
    intro z d t x H
    rw [abs_of_nonneg (H.vector ..).1]
    first
    | exact (H.shrink (by omega) _).trans_lt hh
    | exact (H.peripheral hk _).1.trans_lt hh
    | exact (H.peripheral hk _).2.1.trans_lt hh
    | exact ((H.peripheral hk _).2.2 _).trans_lt hh
    | exact (H.display_bound hk _).trans_lt hu

theorem register_small (S : Spec I) (he : 0 < η) :
    ∃ r, ∀ k, r ≤ k → ∀ i, ∀ {z d t x}, S.Powered z d t x →
      |z k i - (S.rest i:ℝ)| < η :=
  eventually_atTop.1 (eventually_all.2 (S.wire_small he))

end Spec
end Competing.Calendar.Assembly
