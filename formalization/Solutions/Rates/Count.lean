module
public import Solutions.Rates.Horizon
public import Solutions.Proposition3_1

/-! The same search at the left endpoint bounds the orbit count for
both kinds of domain. Injectivity of the supplied list is used on bands. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset
open scoped Classical
namespace Competing
variable {d k : ℕ} {D : Arm d} {q : ℝ} {b : Budget} {R : Domain d}

theorem Arm.orbit.eq_of_common (hD : D.Stochastic) {E F}
    (hE : D.orbit q E) (hF : D.orbit q F) {x} (hx : x ∈ E) (hy : x ∈ F) : E = F := by
  have he := (period_iff.mp (hE.periodic hD hx)).2.2
  have hf := (period_iff.mp (hF.periodic hD hy)).2.2
  exact (hE.sites_of_mem hD hx).symm.trans (by rw [he.symm.trans hf,hF.sites_of_mem hD hy])

theorem Arm.Reps.card (r : D.Reps q b) (hD : D.Stochastic) {a : Fin k → V d}
    (ha : ∀ x, D.chain q x → ∃ i, a i = x) : r.L.card ≤ k := by
  have h (E : ↥r.L) : ∃ i, a i ∈ E.val := by
    have ho := (r.exactList _).mp E.property
    obtain ⟨x,hx⟩ := ho.nonempty
    obtain ⟨i,rfl⟩ := ha x ((ho.periodic hD hx).chain hD)
    exact ⟨i,hx⟩
  choose f hf using h
  have hi : Function.Injective f := by
    intro E F h'
    exact Subtype.ext (orbit.eq_of_common hD ((r.exactList _).mp E.property)
      ((r.exactList _).mp F.property) (hf E) (by rw [h']; exact hf F))
  simpa using Fintype.card_le_of_injective f hi

theorem Domain.valid.lo_mem (h : R.valid D) : (R.lo:ℝ) ∈ R.set := by
  rw [Domain.set_eq]
  exact ⟨le_rfl,by exact_mod_cast h.bounds.2.1⟩

theorem Domain.valid.card (h : R.valid D) (hD : D.Stochastic) (hq : q ∈ R.set)
    (r : D.Reps q b) {a : Fin k → V d} (ha : ∀ x, D.chain R.lo x → ∃ i, a i = x) :
    r.L.card ≤ k := by
  cases R with
  | point v =>
    obtain rfl := (show q = (v:ℝ) from hq)
    exact r.card hD ha
  | @band I m L =>
    have hl := h.2.2.2 _ h.lo_mem
    have hv := h.2.2.2 _ hq
    have h1 (j) : ∃ i, a i = L.site I.left j := ha _ ((hl.2.1 _).mpr ⟨j,rfl⟩)
    choose f hf using h1
    have hi : Function.Injective f := fun i j he =>
      hl.1 ((hf i).symm.trans ((congrArg a he).trans (hf j)))
    exact (r.card (a := L.site q) hD (fun x => (hv.2.1 x).mp)).trans
      (by simpa using Fintype.card_le_of_injective f hi)

namespace Alg

def Rated.start (p : Rated) : Quota :=
  ⟨p.toInstance,p.R.lo,p.valid.bounds.1,p.valid.bounds.2.1.trans_lt p.valid.bounds.2.2⟩

theorem Rated.start_card (p : Rated) (hq : q ∈ p.R.set) (r : p.A.real.Reps q b)
    {w : Discovery.Witness} (hw : Discovery.test p.start w) : r.L.card ≤ w.1 := by
  have hh := hw.1.exact p.good.1 (Discovery.quota p.start) (hw.2.sound p.good.1)
  refine p.valid.card p.good.1 hq r (a := sitesR p.d w.1 w.2.1) fun x hx => ?_
  obtain ⟨i,hi⟩ := (hh x).mp hx
  exact ⟨i,hi.symm⟩

theorem Rated.discovery (p : Rated) : ∃ w, Discovery.test p.start w :=
  Discovery.complete _ (p.valid.finite p.valid.lo_mem)

end Alg
end Competing
