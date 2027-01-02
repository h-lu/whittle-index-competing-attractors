module
public import Solutions.Excursion.Noise

/-! Tracking on a fixed horizon. The kernel need agree with Whittle
only in tubes around the prescribed deterministic trajectory. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Function Filter Finset Real
open scoped Classical
namespace Competing
variable {d : ℕ} {D : Arm d} {b : Budget} {S : Set ℝ} {e c r : ℝ}

abbrev CountRule (d : ℕ) (b : Budget) := Cell d b → Counts d
def Legal (a : CountRule d b) := ∀ x, Feasible b x.val (a x)

def Cell.near (z : V d) (r : ℝ) (x : Cell d b) := tv (Cell.pt x) z < r

def whittle (x : Cell d b) := wCounts b x.val

theorem legalW (d : ℕ) (b : Budget) : Legal (whittle : CountRule d b) :=
  fun x => x.valid.wip_feasible

theorem Arm.kernel_W (hD : D.Stochastic) (b : Budget) :
    Arm.kernel hD _ (legalW d b) = Arm.wChain hD b := rfl

theorem Arm.kernel_mono (hD : D.Stochastic) {a a' : CountRule d b} (ha : Legal a)
    (ha' : Legal a') (x : Cell d b) (he : a x = a' x) (f : Cell d b → ℝ) :
    (kernel hD a ha).T f x = (kernel hD a' ha').T f x := by simp only [FinChain.apply,kernel,he]

theorem Arm.rowMean_W (hD : D.Stochastic) (x : Cell d b) :
    D.rowMean b x.val (whittle x) = D.fluid b.alpha (Cell.pt x) :=
  (x.valid.fluid hD).symm

def agrees (D : Arm d) (a : CountRule d b) (k : ℕ) (z : V d) (r : ℝ) :=
  ∀ j < k, ∀ y, Cell.near ((D.fluid b.alpha)^[j] z) r y → a y = whittle y

namespace Arm

theorem track (hD : D.Stochastic) (S : Set ℝ) (k : ℕ) (he : 0 < e) :
    ∃ r : ℝ, 0 < r ∧ r ≤ e ∧ ∃ c, 0 < c ∧
      ∀ᶠ b in budgets S, ∀ a : CountRule d b, ∀ ha : Legal a, ∀ z, agrees D a k z e →
        ∀ x, Cell.near z r x → ∀ j ≤ k, (kernel hD a ha).inside j x
          (Cell.near ((D.fluid b.alpha)^[j] z) e) (b.decay c) := by
  induction k generalizing e with
  | zero =>
    refine ⟨e,he,le_rfl,1,one_pos,.of_forall fun b a ha z _ x hx j hj => ?_⟩
    obtain rfl := Nat.eq_zero_of_le_zero hj
    exact FinChain.inside_zero _ hx (b.decay_pos _).le
  | succ k ih =>
    let e' := min e (e/2/(flowL d:ℝ))
    have hl := flowL_pos d
    have he' : 0 < e' := lt_min he (by positivity)
    have hv : e' ≤ e := min_le_left ..
    have ht : flowL d * e' ≤ e/2 :=
      (le_div_iff₀' hl).mp (min_le_right ..)
    obtain ⟨r,hr,hr',c,hc,hh⟩ := ih he'
    obtain ⟨u,hu,hh'⟩ := kernel_noise hD S (half_pos he)
    have hp := lt_min hc hu
    refine ⟨r,hr,hr'.trans hv,_,half_pos hp,?_⟩
    filter_upwards [hh,hh',budgets.absorb S hp 2] with b hb hb' hb''
    intro a ha z hz x hx j hj
    have h₀ := hb a ha z (fun i hi y hy => hz i (Nat.lt_succ_of_lt hi) y
      (lt_of_lt_of_le hy hv)) x hx
    by_cases h : j ≤ k
    · exact (h₀ _ h).mono (fun _ hw => lt_of_lt_of_le hw hv)
        (b.decay_anti.antitone ((half_lt_self hp).le.trans (min_le_left ..)))
    have h₁ (i : Cell d b) (hi : Cell.near ((D.fluid b.alpha)^[k] z) e' i) :
        (kernel hD a ha).inside 1 i (Cell.near ((D.fluid b.alpha)^[k+1] z) e) (b.decay u) := by
      refine (hb' a ha i).mono ?_ le_rfl
      intro y hy
      rw [hz k (Nat.lt_succ_self _) i (lt_of_lt_of_le hi hv),rowMean_W hD] at hy
      rw [Cell.near,iterate_succ_apply']
      have h2 := (flow_lip hD b.alpha (Cell.pt i) ((D.fluid b.alpha)^[k] z)).trans
        ((mul_le_mul_of_nonneg_left (le_of_lt hi) hl.le).trans ht)
      exact (tv_triangle _ (D.fluid b.alpha (Cell.pt i)) _).trans_lt (by linarith)
    rw [show j = k+1 by omega]
    refine ((h₀ k le_rfl).then_inside (b.decay_pos u).le h₁).mono (fun _ hv => hv) ?_
    linarith [b.decay_anti.antitone (min_le_left c u),b.decay_anti.antitone (min_le_right c u)]

theorem w_track (hD : D.Stochastic) (S : Set ℝ) (k : ℕ) (he : 0 < e) :
    ∃ c, 0 < c ∧ ∀ᶠ b in budgets S, ∀ x : Cell d b, ∀ j ≤ k,
      (wChain hD b).inside j x (Cell.near ((D.fluid b.alpha)^[j] (Cell.pt x)) e) (b.decay c) := by
  obtain ⟨r,hr,_,c,hc,hh⟩ := track hD S k he
  refine ⟨c,hc,hh.mono fun b hb x => ?_⟩
  exact hb whittle (legalW d b) (Cell.pt x) (fun _ _ _ _ => rfl) x
    (by rwa [Cell.near,tv_self])

end Arm
end Competing
