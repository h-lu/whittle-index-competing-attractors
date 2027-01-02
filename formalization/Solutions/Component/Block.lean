module
public import Solutions.Recurrence.Closure

/-! A return with arbitrarily small errors for the daily map gives
returns under any fixed block length. Lists are repeated before
subsampling, without a bound on their lengths. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter Topology Function
namespace Competing
variable {d : ℕ} {D : Arm d} {q : ℝ} {x : V d} {f : V d → V d} {e : ℝ}

structure Round (f : V d → V d) (x : V d) (e : ℝ) where
  p : ℕ → V d
  n : ℕ
  pos : 0 < n
  base : p 0 = x
  cyclic : ∀ t, p (t+n) = p t
  valid : ∀ t, simplex (p t)
  step : ∀ t, tv (p (t+1)) (f (p t)) ≤ e

namespace Round

theorem add (r : Round f x e) (t k : ℕ) : r.p (t+k*r.n) = r.p t := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.succ_mul,← Nat.add_assoc,r.cyclic,ih]

theorem return_after (r : Round f x e) (t) : ∃ u ≥ t, r.p u = x := by
  refine ⟨t*r.n,Nat.le_mul_of_pos_right _ r.pos,?_⟩
  simpa [r.base] using r.add 0 t

theorem from_after (r : Round f x e) (t u) : ∃ k ≥ t, r.p k = r.p u :=
  ⟨u+t*r.n,(Nat.le_mul_of_pos_right _ r.pos).trans (Nat.le_add_left ..),r.add _ _⟩

theorem prev (r : Round f x e) (t) : ∃ k, r.p (k+1) = r.p t := by
  obtain ⟨k,hk,he⟩ := r.from_after 1 t
  exact ⟨k-1,by rw [Nat.sub_add_cancel hk,he]⟩

end Round
namespace Arm

theorem chain.round (h : D.chain q x) (he : 0 < e) :
    Nonempty (Round (D.fluid q) x e) := by
  obtain ⟨n,p,hn,h₀,h₁,hp⟩ := h.2 e he
  refine ⟨fun t => p (t%n),n,hn,by simpa using h₀,fun t => by simp,
    fun t => (hp _ (Nat.mod_lt t hn)).1,fun t => ?_⟩
  have ht := Nat.mod_lt t hn
  have hv : p ((t+1)%n) = p (t%n+1) := by
    rw [← Nat.mod_add_mod]
    rcases Nat.eq_or_lt_of_le (show t%n+1 ≤ n by omega) with hh|hh
    · rw [hh,Nat.mod_self,h₀,h₁]
    rw [Nat.mod_eq_of_lt hh]
  rw [hv]
  exact (hp _ ht).2

def amplification (d : ℕ) : ℕ → ℝ
  | 0 => 1
  | k+1 => 1 + flowL d * amplification d k

theorem amplification_pos (d k) : 0 < amplification d k := by
  induction k with
  | zero => exact zero_lt_one
  | succ k ih => exact add_pos zero_lt_one (mul_pos (flowL_pos _) ih)

theorem round_error (hd : D.Stochastic) (he : 0 ≤ e) (r : Round (D.fluid q) x e) (k t) :
    tv (r.p (t+k)) ((D.fluid q)^[k] (r.p t)) ≤ amplification d k * e := by
  induction k with
  | zero => simpa [amplification] using he
  | succ k ih =>
    rw [← Nat.add_assoc,iterate_succ_apply',amplification,add_mul,one_mul,mul_assoc]
    exact (tv_triangle _ (D.fluid q (r.p (t+k))) _).trans
      (add_le_add (r.step _) ((flow_lip hd _ _ _).trans
        (mul_le_mul_of_nonneg_left ih (flowL_pos d).le)))

theorem chain.blocks (h : D.chain q x) (hd : D.Stochastic) (k : ℕ) (he : 0 < e) :
    Nonempty (Round ((D.fluid q)^[k]) x e) := by
  have hl := amplification_pos d k
  have hv := div_pos he hl
  obtain ⟨r⟩ := h.round hv
  refine ⟨fun t => r.p (k*t),r.n,r.pos,by simp [r.base],fun t => ?_,
    fun _ => r.valid _,fun t => ?_⟩
  · rw [Nat.mul_add,r.add]
  rw [Nat.mul_succ]
  exact (round_error hd hv.le r k (k*t)).trans_eq (mul_div_cancel₀ _ hl.ne')

end Arm
end Competing
