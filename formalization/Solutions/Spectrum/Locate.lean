module
public import Solutions.Spectrum.Cells
public import Solutions.Reduction.Finite

/-! A terminating search for rational subintervals of open code cells.
All tests involving the irrational endpoints are exact rational comparisons. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter Topology Encodable
namespace Competing
open Alg

theorem limit_positive : 0 < boundaryLimit := by unfold boundaryLimit; positivity
theorem limit_sq : 2 * (boundaryLimit * boundaryLimit) = 1 := by
  unfold boundaryLimit
  rw [← sq,div_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  norm_num

theorem lt_limit (x : ℝ) : x < boundaryLimit ↔ x < 0 ∨ 2*(x*x) < 1 := by
  have hp := limit_positive
  have hs := limit_sq
  constructor
  · intro h
    rcases lt_or_ge x 0 with hx|hx
    · exact Or.inl hx
    exact Or.inr (by nlinarith)
  intro h
  rcases h with h|h
  · exact h.trans hp
  by_contra! hn
  nlinarith

def dyadic (e : ℕ) : ℚ := 1 / (2:ℚ)^(e+4)

theorem pr_two_pow : Primrec (fun e : ℕ => (2:ℚ)^e) := by
  have h := recSteps (fun _ : ℕ => fun e => (2:ℚ)^e) (fun _ => 1)
    (fun _ p => p.2 * 2) (Primrec.const _)
    (Primrec₂.mk (mulQ.comp (Primrec.snd.comp Primrec.snd) (Primrec.const 2)))
    (fun _ => pow_zero _) (fun _ n => pow_succ _ n)
  exact h.comp (Primrec.const 0) Primrec.id

theorem pr_dyadic : Primrec dyadic :=
  divQ.comp (Primrec.const 1) (pr_two_pow.comp
    (Primrec.nat_add.comp Primrec.id (Primrec.const 4)))

variable {X U : Type} [Primcodable U] {u : X → U} {q : X → ℚ} {e : X → ℕ}

theorem below_test (hq : PR u q) (he : PR u e) :
    Test u (fun x => (q x:ℝ) < boundary (e x)) := by
  have a := hq.add (he.map pr_dyadic)
  refine ((a.lt (.const 0)).or (((PR.const 2).mul (a.mul a)).lt (.const 1))).congr ?_
  intro x
  rw [boundary,lt_sub_iff_add_lt,lt_limit]
  simp only [dyadic]
  simp only [← Rat.cast_lt (K := ℝ),Rat.cast_zero,Rat.cast_add,Rat.cast_div,
    Rat.cast_one,Rat.cast_mul,Rat.cast_pow,Rat.cast_ofNat]

theorem above_test (hq : PR u q) (he : PR u e) :
    Test u (fun x => boundary (e x) < q x) := by
  refine (below_test hq he).not.congr fun x => ?_
  exact not_lt.trans ⟨fun h => h.lt_of_ne ((boundary_irr _).ne_rat _),le_of_lt⟩

namespace Construction
variable {d : ℕ} (C : Construction d)

def inner (e : ℕ) (l r : ℚ) :=
  0 < e ∧ C.I.left < l ∧ l < r ∧ r < C.I.right ∧
    boundary (e-1) < C.scaleQ l ∧ (C.scaleQ r:ℝ) < boundary e

theorem scale_test (h : PR u q) : PR u (fun x => C.scaleQ (q x)) :=
  (PR.const (3/5 : ℚ)).add ((h.minus (.const C.J.left)).div
    (.const (5*(C.J.right-C.J.left))))

theorem inner_test {l r : X → ℚ} (he : PR u e) (hl : PR u l) (hr : PR u r) :
    Test u (fun x => C.inner (e x) (l x) (r x)) :=
  ((PR.const 0).nlt he).and (((PR.const C.I.left).lt hl).and ((hl.lt hr).and
    ((hr.lt (.const C.I.right)).and
      ((above_test (C.scale_test hl) (he.nsub (.const 1))).and
        (below_test (C.scale_test hr) he)))))

variable {C} {n : ℕ} {l r : ℚ}

theorem inner.interval (h : C.inner n l r) (hi : C.I.nontrivial) (hj : C.J.nontrivial) :
    let I : Segment := ⟨l,r⟩
    I.nontrivial ∧ I.closed ⊆ C.I.closed ∧
      ∀ x ∈ I.closed, sameCell n (C.ξ x) := by
  obtain ⟨hn,hl,hlr,hr,h1,h2⟩ := h
  have hli : (C.I.left:ℝ) ≤ l := by exact_mod_cast hl.le
  have hri : (r:ℝ) ≤ C.I.right := by exact_mod_cast hr.le
  rw [C.cast_scaleQ] at h1 h2
  refine ⟨⟨hi.1.trans hl,hlr,hr.trans hi.2.2⟩,Set.Icc_subset_Icc hli hri,
    fun x hx => inCell.correct ⟨hn,?_,?_⟩⟩
  · exact h1.trans_le ((C.scale_strict hj).monotone hx.1)
  exact lt_of_le_of_lt ((C.scale_strict hj).monotone hx.2) h2

theorem inner.eventually (hj : C.J.nontrivial)
    (hm : C.quotaAt boundaryLimit ∈ C.I.inside) :
    ∀ᶠ m in atTop, ∀ e : ℕ, m < e → ∃ l r, C.inner e l r := by
  have ht := C.continuous_quotaAt.continuousAt.tendsto.comp boundary_tendsto
  filter_upwards [ht.eventually (lt_mem_nhds hm.1)] with m hlow e he
  have hl := hlow.trans_le ((C.quota_strict hj).monotone
    (boundary_increasing.monotone (by omega : m ≤ e-1)))
  have hr := ((C.quota_strict hj) (boundary_lt e)).trans hm.2
  have hw := (C.quota_strict hj) (boundary_increasing (by omega : e-1 < e))
  obtain ⟨l,hl₁,hl₂⟩ := exists_rat_btwn hw
  obtain ⟨r,hr₁,hr₂⟩ := exists_rat_btwn hl₂
  refine ⟨l,r,by omega,by exact_mod_cast hl.trans hl₁,by exact_mod_cast hr₁,
    by exact_mod_cast hr₂.trans hr,?_⟩
  have h₁ := C.scale_strict hj hl₁
  have h₂ := C.scale_strict hj hr₂
  rw [C.scale_quota hj] at h₁ h₂
  rw [C.cast_scaleQ,C.cast_scaleQ]
  exact ⟨h₁,h₂⟩

end Construction
end Competing
