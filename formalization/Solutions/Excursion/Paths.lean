module
public import Solutions.Excursion.Track

/-! Fixed-time path probabilities, with no early stopping. In particular,
zero-action deterministic landing gives subexponential overlap. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter Topology Function Finset Real
open scoped Classical
namespace Competing
variable {d : ℕ} {D : Arm d} {b : Budget} {n k : ℕ} {q a e : ℝ} {x y : V d}
namespace Arm

theorem Route.power (h : D.Route q x y n a) (hD : D.Stochastic) (hP : D.positive)
    {δ τ : ℝ} (hc : D.Accurate b δ τ) (hq : |b.alpha-q| < δ)
    {m l : Cell d b} (hm : tv x (Cell.pt m) ≤ d/(b.N:ℝ)) (hl : tv y (Cell.pt l) ≤ d/(b.N:ℝ)) :
    b.decay (a+n*(τ/2)) ≤ ((wChain hD b).mat^n) m l := by
  have step {x y : V d} (hx : simplex x) (hy : simplex y) {m l : Cell d b}
      (hm : tv x (Cell.pt m) ≤ d/(b.N:ℝ)) (hl : tv y (Cell.pt l) ≤ d/(b.N:ℝ)) :
      b.decay (D.oneCost q x y + τ/2) ≤ (wChain hD b).P m l := by
    have ht := (abs_le.mp (hc.kernel hD hP hq hx hy hm hl)).2
    refine (b.decay_anti.antitone (sub_le_iff_le_add'.mp ht)).trans_eq ?_
    exact decay_log (wChain_pos hD hP m l) b
  induction h generalizing m with
  | one hx hy he =>
    rw [pow_one,Nat.cast_one,one_mul]
    exact (b.decay_anti.antitone (add_le_add he le_rfl)).trans (step hx hy hm hl)
  | @cons x y z n a v hx ht he ih =>
    let Q := wChain hD b
    obtain ⟨u,hu⟩ := ht.start.roundCell b
    rw [pow_succ',Matrix.mul_apply]
    refine le_trans ?_ (single_le_sum
      (f := fun i => Q.mat m i * (Q.mat^n) i l)
      (fun i _ => mul_nonneg (Q.nonneg ..) (Q.powers_nonneg ..)) (mem_univ u))
    refine le_trans ?_ (mul_le_mul (step hx ht.start hm hu) (ih hu hl)
      (b.decay_pos _).le (Q.nonneg ..))
    rw [← b.decay_add]
    apply b.decay_anti.antitone
    push_cast
    linarith

theorem Route.free (hD : D.Stochastic) (hP : D.positive) (q : ℝ) (hx : simplex x)
    (hn : 0 < n) : D.Route q x ((D.fluid q)^[n] x) n 0 := by
  let p := fun i => (D.fluid q)^[i] x
  have hp (i) : simplex (p i) := iter_simplex hD q hx i
  apply (of_path D q p hn (fun i _ => hp i)).mono
  exact sum_nonpos fun i _ => le_of_eq ((congrArg (D.oneCost q (p i))
    (iterate_succ_apply' ..)).trans (oneCost_fluid hD hP q (hp i)))

theorem power_free (hD : D.Stochastic) (hp : D.positive)
    (S : Set ℝ) (k : ℕ) (he : 0 < e) :
    ∀ᶠ b in budgets S, ∀ n ∈ Set.Ioc (0:ℕ) k, ∀ x y : Cell d b,
      tv ((D.fluid b.alpha)^[n] (Cell.pt x)) (Cell.pt y) ≤ d/(b.N:ℝ) →
        b.decay e ≤ ((wChain hD b).mat^n) x y := by
  obtain ⟨τ,ht,_,hl⟩ := small_rat k he one_pos
  obtain ⟨δ,N,hδ,_⟩ := Alg.PassPack.sizes D ht k
  have ht' : 0 < (τ:ℝ) := Rat.cast_pos.mpr ht
  filter_upwards [(budgets.grow S).eventually (eventually_ge_atTop N)] with b hb
  have hv := hδ.sound hp ht' hb
  intro n hn x y hy
  refine (b.decay_anti.antitone ?_).trans
    ((Route.free hD hp b.alpha x.simplex hn.1).power hD hp hv
      (by rw [sub_self,abs_zero];exact hv.pos) (by rw [tv_self]; positivity) hy)
  linarith [mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn.2) ht'.le]

end Arm
end Competing
