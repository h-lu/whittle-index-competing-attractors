module
public import Solutions.Kick.Path

/-! In the scalar equation keep the unmodified clipped reading even
on the kick date, and add the known correction to the residual. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Competing.Memory
namespace Competing.Calendar.Kick
variable {n t : ℕ} {P : Layout n} {w δ ε : ℚ} {θ : Trim n} {x : Fin n → ℝ}
  {B : Board n} {v y : ℕ → ℝ} {z : ℕ → Space n}

theorem delayed_add {A : Hardware (2*n) (memory n)} (ha : A.φ = B.φ)
    (hv : v (date n) = 0) (y t) :
    A.delayed (insert n v) y t = A.delayed v y t + bonus B t := by
  rw [Hardware.delayed,Hardware.delayed,bonus,← sum_add_distrib,ha]
  refine sum_congr rfl fun k _ => ?_
  change B.φ k (insert n v (back t k)) + A.ψ k (y (back t k)) = B.φ k (v (back t k)) +
    A.ψ k (y (back t k)) + _
  unfold insert
  split
  next he => rw [he,hv];norm_num [Board.φ,clip];ring
  rw [add_zero]

theorem Run.equation (h : Run B ε θ z)
    (hv : activated (cutoff B ε θ z) (date n) = 0) (ht : date n < t) :
    let y := cutoff B ε θ z
    B.residual 0 (activated y) y t = bonus B t := by
  let A := B.apparatus ε θ
  let y := cutoff B ε θ z
  let v := activated y
  have ht' : memory n+2 ≤ t := (enough n).trans ht.le
  have hh := h.device.legal.delay (x := z) (q := 1/2) (u := insert n v)
    h.device.balanced ht' (h.simplex _) (fun s _ _ => h.follows s)
  have hh' : y t = (A.offset (B.table.make ε θ).excess:ℝ) - A.β (1/2) +
      A.delayed (insert n v) y t := hh
  have hz : A.β (1/2) = 0 := by rw [Hardware.β,sub_self,zero_div]
  have hd : (A.offset (B.table.make ε θ).excess:ℝ) - A.β (1/2) + A.delayed v y t =
      B.base v (A.β (1/2)) t + B.passive y t :=
    h.device.delayed (fun k => read_le _) y (1/2)
  rw [delayed_add (h.device.valid.actual h.device.slow h.device.trim).1 (v := v) hv,
    ← add_assoc,hd,hz] at hh'
  change y t - _ = _
  rw [hh',add_sub_cancel_left]

structure Trial (B : Board n) (v y : ℕ → ℝ) : Prop where
  valid : B.Valid
  safe : B.Safe
  reading : ∀ t, v t = read (-y t)
  initial : ∀ t ≤ date n, v t = full n t
  old_slots : ∀ t ≤ date n, 81/10 ≤ y t → ∃ i : Fin n, t ≡ slot i.succ [MOD period n]
  delayed : ∀ t, date n < t → B.residual 0 v y t = bonus B t

theorem trial (h : Cycle P w δ ε θ (1/2) x) (a : Values n) :
    let B := P.board w δ
    let y := cutoff B ε θ (path P w δ ε θ x a)
    Trial B (activated y) y := by
  let B := P.board w δ
  let y := cutoff B ε θ (path P w δ ε θ x a)
  have he (t) (ht : t ≤ date n) : y t = reading P w δ ε θ (1/2) x t := by
    unfold y cutoff
    rw [Function.comp_apply,old_state a ht,h.measured]
  have hi (t) (ht : t ≤ date n) : activated y t = full n t := by
    rw [activated,he t ht];exact h.scalar.active t
  have hz : activated y (date n) = 0 := by
    rw [hi _ le_rfl,full,ite_eq_right]
    exact fun hn => blank n 0 (by rw [slot_zero];exact shrink hn)
  refine ⟨h.built.valid,h.built.safe,fun _ => rfl,hi,?_,fun _ ht => (path_run h a).equation hz ht⟩
  intro t ht
  change 81/10 ≤ y t → _
  rw [he t ht]
  intro hh
  by_contra! hn
  by_cases hm : t ≡ 0 [MOD period n]
  · unfold reading at hh
    rw [h.scalar.marker hm] at hh
    linarith [h.scalar.spacing.lower,h.scalar.quota.1]
  have hl : reading P w δ ε θ (1/2) x t < 7 := (h.scalar.elsewhere hm hn).2
  linarith

namespace Trial
variable (h : Trial B v y)
include h

theorem unit (s) : v s ∈ Set.Icc (0:ℝ) 1 := by rw [h.reading];exact read_le _

theorem track (b) : Track B v y (date n+1) b 1 0 0 := by
  refine ⟨h.valid,by norm_num,by rw [abs_zero];linarith [h.valid.delta.1],le_rfl,
    fun s _ _ => h.unit s,fun s _ _ => ⟨1,by norm_num,h.reading _⟩,?_⟩
  intro s hs _
  change |B.residual 0 v y s| ≤ 0
  rw [h.delayed s (by omega),late B (by unfold edge;omega),abs_zero]

end Trial
end Competing.Calendar.Kick
