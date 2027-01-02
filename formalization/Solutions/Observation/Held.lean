module
public import Solutions.Observation.Start
public import Solutions.Observation.Arrival

/-! Steady rows already present at the beginning of a short observational window give the locked copy estimates without an initial race. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Function
open scoped Classical
namespace Competing

open Memory Function
namespace Calendar
open Logic Logic.Gate
namespace Relay
variable {I : Type} [Fintype I] {U : Logic.Table I} {n s t k l r u a b j T : ℕ}
  {w δ : ℚ} {β η : ℝ} {y : ℕ → ℝ} {i : Fin U.circuit.n}
  {g : Gate I}

local notation "C" => U.circuit
local notation "nn" => U.circuit.n
local notation "B" => U.circuit.layout.board w δ
local notation "L" => period nn
local notation "H" => half nn
local notation "S" => span nn
local notation "D" => (δ:ℝ)
local notation "v" => Signal.activity y
local notation "G" => Board.gates B y
local notation "O" => rows G

local notation "F" => Fin U.circuit.n → ℝ
local notation "Z" => fun t i => Board.raw B i (y (t+slot i.succ))
variable {p q z : Fin U.circuit.n → ℝ}

local notation "A" => fun j : ℕ => rows G (j*L)
local notation "Zₗ" => fun j : ℕ => pre U w δ y (j*L)
local notation "ℳ" => fun j : ℕ => Signal.activity y (j*L)
local notation "Δ" => fun j : ℕ => disturbance U w δ β y (j*L)

variable {ε : ℚ} {θ : Trim U.circuit.n} {q₀ τ : ℝ} {m : ℕ}
  {x e : ℕ → Space U.circuit.n} {d : Bool}
local notation "Ω₀" => Board.apparatus B ε θ
local notation "β₀" => Hardware.β Ω₀ q₀
local notation "Dₜ" => Signal.readings B ε θ q₀ x
local notation "Aₜ" => fun k : ℕ => rows Dₜ (k*L)

variable {c : Bool} {u₁ : ℝ}
local notation "ρ₀" => ((ε:ℝ)*w)⁻¹
local notation "K" => settledFrom δ r
local notation "W" => fun j d => ((ε:ℝ)*w)⁻¹ * Signal.running B ε θ U.coeff d e (j+1)
local notation "R" => (U.R:ℝ)
local notation "uₖ" => fun k d => Signal.u U d ((A) k)
local notation "tₖ" => fun k d => tval U ((A) k) d

structure Held (U : Logic.Table I) (w δ : ℚ) (β : ℝ) (y : ℕ → ℝ) (T b : ℕ) (η : ℝ) : Prop where
  course : Course U w δ β y T
  single : Single U.circuit.n y T
  horizon : b * period U.circuit.n + half U.circuit.n ≤ T
  long : 6000 ≤ b
  heat : ∀ k, k ≤ b → 3/5 ≤ Signal.activity y (k*period U.circuit.n)
  holds : ∀ {k}, 6000 ≤ k → k ≤ b →
    U.Holds (rows ((U.circuit.layout.board w δ).gates y) (k*period U.circuit.n))
  err : η ≤ 3/5
  pos : 0 < η
  errors : ∀ k, 6000 ≤ k → k ≤ b → ∀ i,
    |disturbance U w δ β y (k*period U.circuit.n) i| ≤ η/2

namespace Held
variable (h : Held U w δ β y T b η)
include h

theorem gains : U.Gains := h.course.win.gains

theorem full (hk : 6001+wait δ ≤ k) (hu : k ≤ b) : (ℳ) k = 1 := by
  have hh := h.long
  have hs : Seed nn y := fun j hj _ => h.heat j (by omega)
  have ht := prior_bound hu h.horizon
  exact (h.course.rise hs (k := k) (by omega) (by omega)
    (fun i hi hi' => (guard_fire (h.holds hi (by omega))).out)).2 hk

theorem post (hk : 6000 ≤ k) (hu : k < b) : step U ((A) k) 0 ((Zₗ) (k+1)) η := by
  have hb := prior_bound (show k+1 ≤ b from hu) h.horizon
  have hb' := prior_bound hu.le h.horizon
  have hl := (by norm_num : (3:ℝ)/10 ≤ 3/5)
  simpa only [mul_div_cancel₀ η (by norm_num : (2:ℝ) ≠ 0),mul_div_cancel₀] using
    h.course.accurate h.single (by omega : 4000 ≤ k) hb (h.course.hot (by omega) (hl.trans (h.heat k hu.le)))
      (h.course.hot (by omega) (hl.trans (h.heat (k+1) hu))) (h.errors _ hk hu.le)
      (h.errors _ (by omega) hu)

theorem ready_lock (j : Fin 20) (hk : 6001+j.val ≤ k) (hu : k ≤ b) :
    Group U ((A) k) (Gate.ready j) 1 := by
  induction k generalizing j with
  | zero => omega
  | succ k ih =>
    apply (h.post (by omega : 6000 ≤ k) hu).delay_on h.err
    rw [Logic.Table.earlier];split
    · exact guard_power (h.holds (by omega) (by omega))
    exact ih _ (by simp;omega) (by omega)

theorem outside_lock (hk : startBy δ ≤ k) (hu : k ≤ b) :
    Group U ((A) k) outside 1 := by
  have ht : Bright nn y (k*L) := by
    apply heated
    intro j hj hj'
    have ha : 6001+wait δ ≤ j := by unfold startBy at hk;omega
    exact h.full ha (hj.trans hu)
  exact fun _ hi => h.course.outside_one (length_of (by unfold startBy at hk;omega : 4000 ≤ k))
    (prior_bound hu h.horizon) (mod_pair _ _) ht hi

open Logic.Table

theorem fixed_group (hk : 6020 ≤ k) (hs : startBy δ ≤ k) (hu : k ≤ b) (hg : g ≠ input) :
    Group U ((A) k) g (if lit g then 1 else 0) := by
  have hc := h.holds (by omega : 6000 ≤ k) hu
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ k)
  have ht := h.post (by omega : 6000 ≤ k) hu
  have hp := h.holds (by omega : 6000 ≤ k) (by omega)
  by_cases hl : lit g = true
  · rw [ite_eq_left hl]
    by_cases hi : highGuard g
    · exact fun i hi' => hc.1 i (by rw [hi'];exact hi)
    cases g
    case outside => exact h.outside_lock hs hu
    case clock => exact ht.saturate h.err (legal _) h.gains hp
    case ready j => exact h.ready_lock j (by omega) hu
    case latch c => cases c <;> simp [lit,highGuard] at hi hl
    all_goals simp [lit,highGuard] at hi hl
  rw [ite_eq_right hl]
  by_cases hu' : lowGuard g
  · exact fun i hi => hc.2 i (by rw [hi];exact hu')
  exact ht.suppressed h.err (legal _) hp ⟨hg,by rintro rfl;exact hl rfl⟩
    (Bool.eq_false_iff.mpr hl) hu'

theorem final_copy (hk : 6020 ≤ k) (hs : startBy δ ≤ k) (hu : k ≤ b) (i) :
    |(A) k i - (C).clone ((C).locked lit (β/w)) i| ≤ η := by
  rw [Circuit.clone]
  by_cases hi : (C).group i = input
  · rw [show (C).group i = (C).inp from hi,Circuit.locked_input]
    have ht := prior_bound hu h.horizon
    have hv := h.heat k hu
    have hw := h.course.input_pre h.single (by omega : 4000 ≤ k) ht
      (h.course.hot (by omega) ((by norm_num : (3:ℝ)/10 ≤ 3/5).trans hv)) hi
    have he := h.errors k (by omega) hu i
    have hl := clip_error (show |(Zₗ) k i - (1/2-β/w)| ≤ η by
      rw [hw,add_sub_cancel_left];linarith [h.pos])
    rw [read_of_mem h.course.input_mem] at hl
    exact hl
  rw [Circuit.locked_const _ _ (show (C).group i ≠ (C).inp from hi),
    h.fixed_group hk hs hu hi i rfl,sub_self,abs_zero]
  exact h.pos.le

end Held

def extent (n : ℕ) (δ : ℚ) := (startBy δ + 6000)*period n
theorem extent_large (n : ℕ) (δ : ℚ) : 3*span n < extent n δ := by
  rw [span,extent,← mul_assoc]
  apply Nat.mul_lt_mul_of_pos_right _ (length_pos _)
  unfold startBy;omega

theorem extent_phase (n : ℕ) (δ : ℚ) : extent n δ ≡ 0 [MOD period n] :=
  mod_period ..

theorem Held.approach (h : Held U w δ β₀ y (extent nn δ) (startBy δ+5999) η)
    (hv : Physical U w δ ε θ q₀ y x e)
    (hc : Cycle (C).layout w δ ε θ q₀ ((C).state Logic.Table.lit w β₀))
    (he : ∀ u, u ≤ extent nn δ → ‖e u‖ ≤ η) :
    ‖x (extent nn δ) - orbit (C).layout w δ ε θ q₀ ((C).state Logic.Table.lit w β₀) 0‖ ≤
      Signal.amplify hv.path.built * η := by
  rw [← hc.periodic (extent_phase nn δ)]
  have ht : 6020 ≤ startBy δ := by unfold startBy;omega
  refine hv.tracking h.course h.single hc (extent_large ..) le_rfl
    (a := startBy δ) ?_ le_rfl (fun _ _ hu => he _ hu) ?_ ?_
  · rw [extent,add_mul,span,← mul_assoc];exact le_rfl
  · intro j hj hu
    exact h.full (by unfold startBy at hj;omega) hu
  exact fun _ hj hu => h.final_copy (ht.trans hj) hj hu

theorem Mild.held (h : Mild U w δ ε θ τ)
    (hv : Physical U w δ ε θ q₀ y x e) (hc : Course U w δ β₀ y (extent nn δ))
    (hs : Single nn y (extent nn δ))
    (he : ∀ t, t ≤ extent nn δ → ‖e t‖ ≤ τ)
    (hy : ∀ t, t < extent nn δ → t ≡ 0 [MOD L] → 3/5 ≤ v t)
    (hf : ∀ t, t+H ≤ extent nn δ → t ≡ 0 [MOD L] → U.Steady w δ y t) :
    Held U w δ β₀ y (extent nn δ) (startBy δ+5999) (allowance U w δ ε θ*τ) := by
  have hb : (startBy δ+5999)*L+H ≤ extent nn δ := by
    unfold extent
    rw [show startBy δ+6000 = (startBy δ+5999)+1 by omega,Nat.succ_mul (startBy δ + 5999)]
    have := half_pos nn;unfold period;omega
  have hl := half_pos nn
  refine ⟨hc,hs,hb,by unfold startBy;omega,fun k hk => ?_,fun {k} _ hk =>
    (hf _ (prior_bound hk hb) (mod_period ..)).holds,by linarith [h.small],h.pos.trans_le h.bound,
    fun k hk hu => h.errors hv he hk (prior_bound hu hb)⟩
  exact hy _ (by have := prior_bound hk hb;omega) (mod_period ..)

theorem Held.arrive (h : Held U w δ β₀ y (extent nn δ) (startBy δ+5999) η)
    (hv : Physical U w δ ε θ q₀ y x e)
    (hc : Cycle (C).layout w δ ε θ q₀ ((C).state Logic.Table.lit w β₀))
    (he : ∀ u, u ≤ extent nn δ → ‖e u‖ ≤ η) :
    ‖x (extent nn δ) - goal U w δ ε θ q₀ true‖ ≤ Signal.amplify hv.path.built * η := by
  rw [goal,ite_eq_left rfl]
  exact h.approach hv hc he

theorem Physical.empty (hv : Physical U w δ ε θ q₀ y x e)
    (h : Course U w δ β₀ y (extent nn δ))
    (he : ∀ u, u ≤ extent nn δ → ‖e u‖ ≤ η)
    (ha : ∀ u, u < extent nn δ → v u = 0) :
    ‖x (extent nn δ) - goal U w δ ε θ q₀ false‖ ≤ Signal.amplify hv.path.built * η := by
  rw [goal,ite_eq_right Bool.false_ne_true]
  exact hv.silence h (extent_large ..) le_rfl (fun u _ => he u) (fun u _ => ha u)

end Relay
end Calendar
end Competing
