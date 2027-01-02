module
public import Solutions.Theorem3_6
public import Solutions.Lemma2_3

/-! Strict tree comparisons via the values of the field on the list. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset
open scoped Classical
namespace Competing
variable {d : ℕ} {D : Arm d} {A : RationalArm d} {q : ℝ} {p : V d} {E : Orbit d}

namespace Arm

theorem minimizing.le (h : D.minimizing q E) (F : Orbit d) : D.u q F = D.tree q F - D.tree q E := by
  unfold u
  rw [← sub_eq_zero.mp h.2]

theorem minimizing.low (h : D.minimizing q E) (hf : D.finiteChain q) (hD : D.Stochastic)
    {F} (hF : D.orbit q F) : D.tree q E ≤ D.tree q F :=
  sub_nonneg.mp ((u_nonneg hf hD hF).trans_eq (h.le _))

theorem sole.only (h : D.sole q p) (hp : D.Fixed q p)
    (hf : D.finiteChain q) (hD : D.Stochastic) (hm : D.minimizing q E) : E = {p} := by
  by_contra he
  exact (h E hm.1 he).not_ge (hm.low hf hD hp.orbit)

theorem sole.minimizing (h : D.sole q p) (hp : D.Fixed q p)
    (hf : D.finiteChain q) (hD : D.Stochastic) : D.minimizing q {p} := by
  obtain ⟨F,hF⟩ := minimizing_exists hf hD ⟨_,hp.orbit⟩
  rwa [← h.only hp hf hD hF]

theorem beaten.iff (hp : D.Fixed q p) (hf : D.finiteChain q) (hD : D.Stochastic) :
    D.beaten q p ↔ 0 < D.u q {p} := by
  constructor
  · rintro ⟨F,hF,_,hl⟩
    have hh := u_nonneg hf hD hF
    unfold u at hh ⊢
    linarith
  · intro h
    obtain ⟨F,hF⟩ := minimizing_exists hf hD ⟨_,hp.orbit⟩
    rw [hF.le] at h
    exact ⟨F,hF.1,fun e => by rw [e] at h; linarith,sub_pos.mp h⟩

def selectSite (D : Arm d) (q : ℝ) (b : Bool) (x : V d) : Prop :=
  if b then D.fluid q x = x else D.fluid q x ≠ x

def strictRates (D : Arm d) (q : ℝ) (b : Bool) :=
  ∀ x, D.chain q x → D.selectSite q b x → 0 < D.rate q x

end Arm

namespace RationalArm.good

theorem strict_false (h : A.good) (hp : A.real.Fixed q p) (hf : A.real.finiteChain q) :
    A.real.strictRates q false ↔ A.real.sole q p := by
  have hq : q ∈ Set.Ioo (0:ℝ) 1 := ⟨hp.1,hp.2.1⟩
  constructor
  · intro hg E hE hne
    obtain ⟨x,hx⟩ := hE.nonempty
    have hs := hE.simplex h.1 hx
    have hv : A.real.fluid q x ≠ x := by
      intro he
      have he' := ((h.fixed_iff hq x).mp ⟨hp.1,hp.2.1,hs,he⟩).trans ((h.fixed_iff hq p).mp hp).symm
      exact hne (Arm.orbit.eq_of_common h.1 hE hp.orbit hx (mem_singleton.mpr he'))
    have hu := hg x ((hE.periodic h.1 hx).chain h.1) (by simpa [Arm.selectSite])
    rw [hE.rate_eq hf h.1 h.pos hx] at hu
    obtain ⟨F,hF⟩ := Arm.minimizing_exists hf h.1 ⟨_,hp.orbit⟩
    have he : F = {p} := by
      obtain ⟨y,hy⟩ := hF.1.nonempty
      have hy' : A.real.fluid q y = y := by
        by_contra hn
        have hm := hg y ((hF.1.periodic h.1 hy).chain h.1) (by simpa [Arm.selectSite])
        rw [hF.1.rate_eq hf h.1 h.pos hy,hF.2] at hm
        exact lt_irrefl _ hm
      have eq := ((h.fixed_iff hq y).mp ⟨hp.1,hp.2.1,hF.1.simplex h.1 hy,hy'⟩).trans
        ((h.fixed_iff hq p).mp hp).symm
      exact Arm.orbit.eq_of_common h.1 hF.1 hp.orbit hy (mem_singleton.mpr eq)
    rw [hF.le,he] at hu
    exact sub_pos.mp hu
  · intro hs x hx hg
    obtain ⟨n,hn⟩ := hf.period h.1 hx
    have ho : A.real.orbit q (A.real.sites q x n) := ⟨x,n,hn,rfl⟩
    have hm := hn.iter_mem 0
    change x ∈ _ at hm
    rw [ho.rate_eq hf h.1 h.pos hm,(hs.minimizing hp hf h.1).le]
    refine sub_pos.mpr (hs _ ho ?_)
    intro he
    rw [he,mem_singleton] at hm
    subst x
    exact (show A.real.fluid q p ≠ p from hg) hp.2.2.2

theorem strict_true (h : A.good) (hp : A.real.Fixed q p) (hf : A.real.finiteChain q) :
    A.real.strictRates q true ↔ A.real.beaten q p := by
  rw [Arm.beaten.iff hp hf h.1]
  have he := hp.orbit.rate_eq hf h.1 h.pos (mem_singleton_self p)
  refine ⟨fun hs => (hs p (hp.period.chain h.1) (by simpa [Arm.selectSite] using hp.2.2.2)).trans_eq he,
    fun hh x hx hg => ?_⟩
  have hq : q ∈ Set.Ioo (0:ℝ) 1 := ⟨hp.1,hp.2.1⟩
  have hx' : A.real.Fixed q x := ⟨hp.1,hp.2.1,hx.1,by simpa [Arm.selectSite] using hg⟩
  rw [((h.fixed_iff hq x).mp hx').trans ((h.fixed_iff hq p).mp hp).symm,he]
  exact hh

end RationalArm.good
end Competing
