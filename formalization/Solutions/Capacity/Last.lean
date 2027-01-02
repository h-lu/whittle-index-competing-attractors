module
public import Solutions.Capacity.Replace

/-! Comparison at the last reference step, restricted to predecessors
in the good ball. For the optimal rule only a one-sided bound is used. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Real Finset
open scoped Classical
namespace Competing.FinChain
variable {X : Type*} [Fintype X] {p f g : X → ℝ} {Q R : FinChain X}
  {A G : X → Prop} {e E F D : ℝ} {k : ℕ}

theorem const_reset (hr : ∀ i, (Q.T^k) f i = E) :
    (Q.T^k) (Q.T f) = fun _ => E := by
  rw [← mul_apply_eq_comp,← pow_succ,pow_succ',mul_apply_eq_comp,
    funext hr,Q.const]

namespace Balanced
variable (hp : R.Balanced p)
include hp

theorem last_low (h : Q.sameOn R A) (hl : 0 ≤ f) (hu : f ≤ fun _ => 1)
    (he : 0 ≤ e) (hc : ∀ i, G i → Q.T f i ≤ e)
    (hr : ∀ i, (Q.T^k) f i = E) (hg : ∀ i, (Q.T^k) (miss G) i ≤ F) :
    E ≤ av p f + F + (k+1:ℝ)*e*av p (miss A) := by
  let g := keep G (Q.T f)
  obtain ⟨h1,h2⟩ := Q.T_bound hl hu
  have hv : g ≤ R.T f + e • miss A := by
    intro i
    rw [Pi.add_apply,Pi.smul_apply,smul_eq_mul,miss]
    split
    next hi => rw [mul_zero,add_zero,← h i hi]; exact (keep_diff G h1 h2).1 i
    rw [mul_one]
    exact ((keep_bounds G h1 hc he).2 i).trans (le_add_of_nonneg_left ((R.T_bound hl hu).1 i))
  have h3 := hp.av_mono hv
  rw [map_add,map_smul,smul_eq_mul,hp.av_T] at h3
  have h4 := Q.pow_mono (keep_diff G h1 h2).2 k
  rw [const_reset hr,map_add] at h4
  have h5 := hp.av_mono h4
  rw [hp.av_const,map_add] at h5
  have h6 := hp.av_mono (g := fun _ => F) hg
  rw [hp.av_const] at h6
  have h7 := keep_bounds G h1 hc he
  have h8 := (abs_le.mp (hp.replace_steps h h7.1 h7.2 k)).1
  unfold g at *
  linarith

theorem last_high (h : Q.sameOn R A) (hl : 0 ≤ f) (hu : f ≤ fun _ => 1)
    (he : 0 ≤ e) (hc : ∀ i, G i → Q.T f i ≤ e) (hc' : ∀ i, G i → R.T f i ≤ e)
    (hr : ∀ i, (Q.T^k) f i = E) :
    av p (keep G (R.T f)) ≤ E + (k+1:ℝ)*e*av p (miss A) := by
  obtain ⟨h1,h2⟩ := Q.T_bound hl hu
  have hv : keep G (R.T f) ≤ keep G (Q.T f) + e • miss A := by
    intro i
    rw [Pi.add_apply,Pi.smul_apply,smul_eq_mul,miss]
    split
    next hi => rw [mul_zero,add_zero,keep,keep,h i hi]
    rw [mul_one]
    exact ((keep_bounds G (R.T_bound hl hu).1 hc' he).2 i).trans
      (le_add_of_nonneg_left ((keep_bounds G h1 hc he).1 i))
  have h3 := hp.av_mono hv
  rw [map_add,map_smul,smul_eq_mul] at h3
  have h4 := Q.pow_mono (keep_diff G h1 h2).1 k
  rw [const_reset hr] at h4
  have h5 := hp.av_mono h4
  rw [hp.av_const] at h5
  have h7 := keep_bounds G h1 hc he
  have h8 := (abs_le.mp (hp.replace_steps h h7.1 h7.2 k)).2
  linarith

theorem under_control (h : Q.sameOn R A) (hl : 0 ≤ f) (hu : f ≤ fun _ => 1)
    (he : 0 ≤ e) (hc : ∀ i, G i → Q.T f i ≤ e) (hc' : ∀ i, G i → R.T f i ≤ e)
    (hr : ∀ i, (Q.T^k) f i = E) :
    av p f ≤ E + (k+1:ℝ)*e*av p (miss A) + av p (miss G) := by
  obtain ⟨h1,h2⟩ := R.T_bound hl hu
  have hh := hp.av_mono (keep_diff G h1 h2).2
  rw [hp.av_T,map_add] at hh
  exact hh.trans (add_le_add (hp.last_high h hl hu he hc hc' hr) le_rfl)

theorem lost_time (hg : R.absorbing G) (hu : ∀ i, R.duration G i ≤ D) :
    av p (miss G) ≤ D * av p (keep G (R.T (miss G))) := by
  have hv : miss G ≤ (R.duration G - R.T (R.duration G)) + D • keep G (R.T (miss G)) := by
    intro i
    simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,keep]
    by_cases hi : G i
    · rw [ite_eq_left hi,hg.zero hi,miss,ite_eq_left hi]
      have hh : R.duration G ≤ D • miss G := by
        intro j
        rw [Pi.smul_apply,smul_eq_mul,miss]
        split
        next hj => rw [hg.zero hj,mul_zero]
        rw [mul_one];exact hu _
      have h := R.mono hh i
      rw [map_smul,Pi.smul_apply,smul_eq_mul] at h
      linarith
    rw [ite_eq_right hi,hg.eq i,ite_eq_right hi,miss,ite_eq_right hi]
    linarith
  have h1 := hp.av_mono hv
  rwa [map_add,map_sub,hp.av_T,sub_self,zero_add,map_smul,smul_eq_mul] at h1

end Balanced
end Competing.FinChain
