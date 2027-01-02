module
public import Solutions.Excursion.Cost

/-! The normalization fixes the least bias on the fixed ball. We control
the rest of this ball by a common rounded endpoint, absorbing a term
proportional to its own oscillation. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter Topology Finset Real
open scoped Classical
namespace Competing
namespace FinChain
variable {X : Type*} [Fintype X] {Q : FinChain X} {S : X → Prop} {g : X → ℝ}
  {K M T : ℝ}

theorem drift_abs (hf : ∀ y, |g y - Q.T g y| ≤ K) (x : X) (n : ℕ) :
    |g x - (Q.T^n) g x| ≤ n*K := by
  refine abs_le.mpr ⟨?_,drift_upper (fun y => (abs_le.mp (hf y)).2) x n⟩
  simpa only [mul_neg] using drift_lower (fun y => (abs_le.mp (hf y)).1) x n

theorem absorbing.control (hs : Q.absorbing S) (hk : 0 ≤ K) (ht : ∀ i, Q.duration S i ≤ T)
    (hf : ∀ i, |g i - Q.T g i| ≤ K) (hS : ∀ i, S i → g i ∈ Set.Icc 0 M) (i : X) :
    g i ∈ Set.Icc (-(K*T)) (M+K*T) := by
  have hl := hs.majorize (f := -g) (M := 0) (K := K)
    (fun j hj => neg_nonpos.mpr (hS j hj).1) (fun j _ => by
      rw [map_neg,Pi.neg_apply,Pi.neg_apply];linarith [abs_le.mp (hf j)]) i
  rw [Pi.neg_apply] at hl
  have hu := hs.majorize (fun j hj => (hS j hj).2)
    (fun j _ => sub_le_iff_le_add.mp (abs_le.mp (hf j)).2) i
  constructor <;> linarith [mul_le_mul_of_nonneg_left (ht i) hk]

theorem absorbing.small [DecidableEq X] (hs : Q.absorbing S)
    {e p ε : ℝ} {n : ℕ} {y : X} (hp : 0 < p) (he : 0 ≤ e) (hk : 0 ≤ K)
    (ht : 0 ≤ T) (hm : ∀ i, Q.duration S i ≤ T)
    (hsmall : ∀ U, T ≤ U →
      2*(n*K+(2*K+1)*U*e) ≤ p * (min (1/2) (ε/2)*U))
    (hy : S y) (hc : ∀ x, S x → Q.inside n x S e ∧ p ≤ (Q.mat^n) x y)
    (hn : (∃ i, S i ∧ g i = 0) ∧ ∀ i, S i → 0 ≤ g i)
    (hf : ∀ i, |g i - Q.T g i| ≤ K) (i : X) (hi : S i) :
    g i ∈ Set.Icc 0 (ε*T) := by
  obtain ⟨z,hz,heq⟩ := hn.1
  obtain ⟨x,hx,hu⟩ := exists_max_image (univ.filter S) g ⟨z,mem_filter.mpr ⟨mem_univ _,hz⟩⟩
  have hv : ∀ j, S j → g j ∈ Set.Icc 0 (g x) :=
    fun j hj => ⟨hn.2 j hj,hu j (mem_filter.mpr ⟨mem_univ _,hj⟩)⟩
  have hb := hs.control hk hm hf hv
  have hx' := (mem_filter.mp hx).2
  have ha := hn.2 _ hx'
  have hh := oscillation (Q := Q) (f := g) (e := e) (K := n*K) (M := g x+2*K*T)
    hy hp.le (by positivity) (fun a b => by linarith [(hb a).2,(hb b).1])
    (fun a h => ⟨n,(hc a h).1,(hc a h).2,drift_abs hf a n⟩) hx' hz
  rw [heq,sub_zero] at hh
  have h1 := hsmall _ (le_add_of_nonneg_left ha)
  have h2 : g x + 2*K*T ≤ (2*K+1)*(g x+T) := by nlinarith
  have h3 : g x ≤ min (1/2) (ε/2) * (g x+T) := le_of_mul_le_mul_left
    (hh.trans ((by linarith [mul_le_mul_of_nonneg_right h2 he] :
      2*(n*K+(g x+2*K*T)*e) ≤ 2*(n*K+(2*K+1)*(g x+T)*e)).trans h1)) hp
  refine ⟨hn.2 _ hi,(hv i hi).2.trans ?_⟩
  linarith [mul_le_mul_of_nonneg_right (min_le_left (1/2) (ε/2)) ha,
    mul_le_mul_of_nonneg_right (min_le_right (1/2) (ε/2)) ht]

end FinChain
namespace Candidate.regions
variable {d : ℕ} {C : Construction d} {ε : ℝ}

theorem fixed_small (hr : regions C) (ht : transfer C) (he : 0 < ε) :
    ∀ᶠ b in budgets C.J.closed, ∀ (ι : Initial d b) h, C.poisson ι h →
      ∀ i : Cell d b, C.base i → Bias.grid b h i ∈ Set.Icc 0 (ε*C.T₀ b) := by
  obtain ⟨c,_,hc,_,hh⟩ := hr.growth ht
  obtain ⟨u,hu,hu'⟩ := hr.block ht C.time
  have hk := C.K_pos
  obtain ⟨p,hp,hp'⟩ := budgets.small_product C.J.closed hc hu
    (lt_min (by norm_num : (0:ℝ) < 1/2) (half_pos he)) (C.time*C.K) (2*C.K+1)
    (by positivity) (by positivity)
  filter_upwards [hr.duration ht,hh.eventually,hu',hp',ht.coefficients,
    Arm.power_free ht.1.1.1 ht.1.1.pos C.J.closed C.time hp,
    budgets.grid C.J.closed d hr.radius,budgets.quota C.J.closed]
      with b hv hg hblock hsmall hav hpow hgrid hq
  obtain ⟨hs,_,hm,_⟩ := hv
  have hl := hg.2.1
  rw [← b.decay_neg] at hl
  obtain ⟨y,hy⟩ := hr.2.2.1.roundCell b
  have hy' : C.base y := ⟨y.simplex,by rw [tv_symm];exact hy.trans hgrid.le⟩
  intro ι h hh
  refine hs.small (n := C.time) (b.decay_pos p) (b.decay_pos u).le hk.le ((b.decay_pos _).le.trans hl)
    hm (fun T hT => hsmall T (hl.trans hT)) hy' ?_ (hh.normal hs.1)
    (hh.control ht.1.1 (hav ι).1)
  intro x hx
  exact ⟨(hblock x).1 hx _ le_rfl le_rfl,hpow _ ⟨hr.time hq,le_rfl⟩ x y
    (by rwa [hr.land hq hx])⟩

theorem global (hr : regions C) (ht : transfer C) :
    ∀ᶠ b in budgets C.J.closed, ∀ (ι : Initial d b) h, C.poisson ι h →
      ∀ i : Cell d b, |Bias.grid b h i| ≤ (1+C.K)*C.T₀ b := by
  filter_upwards [hr.duration ht,hr.fixed_small ht one_pos,ht.coefficients] with b hv hs ha
  obtain ⟨hb,_,hm,_⟩ := hv
  intro ι h hh i
  have hf := hb.control C.K_pos.le hm (hh.control ht.1.1 (ha ι).1) (hs ι h hh) i
  have ht' := (hb.nonneg i).trans (hm i)
  exact abs_le.mpr (by constructor <;> linarith [hf.1,hf.2])

end Candidate.regions
end Competing
