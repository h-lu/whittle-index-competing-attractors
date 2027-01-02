module
public import Solutions.Pulse.Drop

/-! Bound stationary leakage even when the boundary of the base is
not mapped strictly inside. Shift the observable by one landing block
before solving the Poisson equation. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter Topology Finset Real
open scoped Classical
namespace Competing.FinChain
variable {X : Type*} [Fintype X] {B : X → Prop} {Q : FinChain X} {p : X → ℝ}
  {D e : ℝ} {k : ℕ}

theorem Balanced.power_sum (hp : Q.Balanced p) (g : X → ℝ) (n : ℕ) :
    ∑ x, p x * (Q.T^n) g x = ∑ x, p x * g x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ',mul_apply_eq_comp,hp.2.2,ih]

theorem absorbing.positive_chain [DecidableEq X] (h : Q.absorbing B) : Q.Positive :=
  ⟨1,one_pos,fun x y => by rw [pow_one];exact h.2 x y⟩

theorem absorbing.leakage [DecidableEq X] (h : Q.absorbing B) (hp : Q.Balanced p)
    (hk : 0 < k) (hD : 0 ≤ D) (he : 0 ≤ e) (hu : ∀ i, Q.duration B i ≤ D)
    (ha : ∀ i, B i → ∀ n ∈ Set.Icc k (k+k), Q.inside n i B e) :
    ∑ x, p x * miss B x ≤ (1+D)*e := by
  let r := (Q.T^k) (miss B)
  obtain ⟨y,hy⟩ := h.1
  obtain ⟨c,f,_,hf⟩ := h.positive_chain.poisson r y
  have hc := hp.gain hf
  unfold r at hc
  rw [hp.power_sum] at hc
  have hc' : 0 ≤ c := hc ▸ (sum_nonneg fun i _ => mul_nonneg (hp.1 i) ((miss_unit B).1 i))
  obtain ⟨x,hx,hm⟩ := exists_max_image (univ.filter B) f ⟨y,mem_filter.mpr ⟨mem_univ _,hy⟩⟩
  have hv (i) (hi : B i) : f i ≤ f x := hm i (mem_filter.mpr ⟨mem_univ _,hi⟩)
  have hb := h.majorize (K := 1) hv (fun i _ => by
    have hh : r i ≤ 1 := (Q.pow_unit k B).2 i
    linarith [hf i])
  have hx' := ha _ (mem_filter.mp hx).2
  have ht := (hx' k ⟨le_rfl,Nat.le_add_right ..⟩).upper hD hv
    (fun i => by linarith [hb i,hu i])
  have heq : f - Q.T f = r - fun _ => c := by
    ext i
    rw [Pi.sub_apply,Pi.sub_apply]
    linarith [hf i]
  have hl : f x - (Q.T^k) f x ≤ k*(e-c) := by
    rw [← telescope,heq]
    refine (sum_le_sum (g := fun _ => e-c) fun j hj => ?_).trans_eq (by simp [mul_sub])
    have hj' := (mem_range.mp hj).le
    have h1 := hx' (j+k) ⟨Nat.le_add_left ..,Nat.add_le_add_right hj' _⟩
    rw [inside,pow_add,mul_apply_eq_comp] at h1
    rw [map_sub,Q.pow_const,Pi.sub_apply]
    exact sub_le_sub h1 le_rfl
  have h1 : (1:ℝ) ≤ k := by exact_mod_cast hk
  rw [hc]
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hk : (0:ℝ) < k)
  linarith [le_mul_of_one_le_left (mul_nonneg hD he) h1]

end Competing.FinChain
