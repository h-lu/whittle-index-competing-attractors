module
public import Solutions.Excursion.Block

/-! A maximum principle with two stopping sets. One-step control applies
outside the gate. Strict block drift after stopping at the base rules
out a maximum on the costly part of the gate. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter Topology Finset Real
open scoped Classical
namespace Competing.FinChain
variable {X : Type*} [Fintype X] {Q : FinChain X} {B G A : X → Prop} {g f : X → ℝ}
  {M K D δ e ε : ℝ} {k : ℕ}

theorem abs_pow_T (Q : FinChain X) (g : X → ℝ) (k : ℕ) (x : X) :
    |(Q.T^k) g x| ≤ (Q.T^k) (fun i => |g i|) x := by
  apply abs_le.mpr
  refine ⟨neg_le.mp ?_,Q.pow_mono (fun i => le_abs_self (g i)) _ _⟩
  have ht := Q.pow_mono (f := -g) (g := fun i => |g i|) (fun j => neg_le_abs (g j)) k x
  rwa [map_neg,Pi.neg_apply] at ht

theorem maximum (hg : Q.absorbing G) (hbg : ∀ i, B i → G i) (hga : ∀ i, G i → B i ∨ A i)
    (hd : ∀ i, Q.duration G i ≤ D) (hk : 0 ≤ K) (hD : 0 ≤ D)
    (he : K*D*e < δ) (hb : ∀ i, B i → f i ≤ M)
    (h₁ : ∀ i, ¬B i → f i - Q.T f i ≤ K)
    (h₂ : ∀ i, A i → (Q.stopped B).inside k i A e ∧
      f i - ((Q.stopped B).T^k) f i ≤ -δ) (i : X) :
    f i ≤ M + K*D := by
  obtain ⟨y,hy⟩ := hg.1
  obtain ⟨x,hx,hm⟩ := exists_max_image (univ.filter (fun j => G j ∨ A j)) f
    ⟨y,mem_filter.mpr ⟨mem_univ _,Or.inl hy⟩⟩
  have hu : ∀ j, G j ∨ A j → f j ≤ f x := fun j hj => hm j (mem_filter.mpr ⟨mem_univ _,hj⟩)
  have hv (j) : f j ≤ f x + K*D := (hg.majorize (fun l hl => hu l (Or.inl hl))
    (fun l hl => sub_le_iff_le_add.mp (h₁ _ (mt (hbg l) hl))) j).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hd j) hk))
  refine (hv i).trans (add_le_add ?_ le_rfl)
  have h : B x ∨ A x := ((mem_filter.mp hx).2).elim (hga x) Or.inr
  rcases h with h|h
  · exact hb x h
  obtain ⟨ha,hdr⟩ := h₂ x h
  linarith [ha.upper (mul_nonneg hk hD) (fun j hj => hu j (Or.inr hj)) hv]

def penalty (ε : ℝ) (g m : X → ℝ) := (fun i => |g i|) - ε • m

theorem penalty_bound (Q : FinChain X) (ε : ℝ) (g m : X → ℝ) (n : ℕ) (i : X) :
    penalty ε g m i - (Q.T^n) (penalty ε g m) i ≤
      |g i - (Q.T^n) g i| - ε*(m i - (Q.T^n) m i) := by
  simp only [penalty,map_sub,map_smul,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  linarith [Q.abs_pow_T g n i,abs_sub_abs_le_abs_sub (g i) ((Q.T^n) g i)]

theorem absorbing.excursion (hb : Q.absorbing B) (hg : Q.absorbing G)
    (hbg : ∀ i, B i → G i) (hga : ∀ i, G i → B i ∨ A i)
    (hd : ∀ i, Q.duration G i ≤ D) (hk : 0 ≤ K) (hD : 0 ≤ D) (hε : 0 < ε)
    (he : K*D*e < k*ε/4) (h₀ : ∀ i, B i → |g i| ≤ M)
    (h₁ : ∀ i, |g i - (Q.stopped B).T g i| ≤ K)
    (h₂ : ∀ i, A i → (Q.stopped B).inside k i A e ∧
      (k:ℝ)/2 ≤ Q.duration B i - ((Q.stopped B).T^k) (Q.duration B) i ∧
      |g i - ((Q.stopped B).T^k) g i| ≤ k*(ε/4)) (i : X) :
    |g i| ≤ M + K*D + ε*Q.duration B i := by
  apply sub_le_iff_le_add.mp
  refine maximum (f := penalty ε g (Q.duration B)) (k := k) hg hbg hga hd hk hD he ?_ ?_ ?_ i
  · intro j hj
    simpa only [penalty,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,hb.zero hj,mul_zero,sub_zero] using h₀ j hj
  · intro j hj
    have hv := penalty_bound Q ε g (Q.duration B) 1 j
    rw [pow_one] at hv
    have hh := h₁ j
    rw [stopped_T,ite_eq_right hj] at hh
    refine hv.trans (sub_le_iff_le_add.mpr ?_)
    rw [hb.eq j,ite_eq_right hj,add_sub_cancel_right]
    linarith
  intro j hj
  obtain ⟨hv,hj',hh⟩ := h₂ j hj
  exact ⟨hv,(penalty_bound _ ε g _ k j).trans
    (by linarith [mul_le_mul_of_nonneg_left hj' hε.le])⟩

end Competing.FinChain
