module
public import Solutions.Costs.Grid

/-! Count words of a prescribed histogram by numbering the occurrences
of each letter. The unrestricted objects are permutations of labelled
occurrences. This counts zero multiplicities as factorial zero. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset
open scoped Classical
namespace Competing.Word
variable {J : Type} [Fintype J] [DecidableEq J] {n : ℕ} {c : J → ℕ}

def hist (w : Fin n → J) (j : J) := (univ.filter fun i => w i = j).card

theorem total (w : Fin n → J) : ∑ j, hist w j = n := by
  simp only [hist,card_filter]
  rw [sum_comm]
  simp

abbrev Words (n : ℕ) (c : J → ℕ) := {w : Fin n → J // hist w = c}
abbrev Letters (c : J → ℕ) := Σ j, Fin (c j)
abbrev Tags (w : Words n c) := ∀ j, {i // w.val i = j} ≃ Fin (c j)

def number (u : Σ w : Words n c, Tags w) : Fin n ≃ Letters c :=
  (Equiv.sigmaFiberEquiv u.1.val).symm.trans (Equiv.sigmaCongrRight u.2)

omit [Fintype J] in
theorem number_apply (w : Words n c) (g : Tags w) (i : Fin n) :
    number ⟨w,g⟩ i = ⟨w.val i,g (w.val i) ⟨i,rfl⟩⟩ := rfl

omit [Fintype J] in
theorem number_inj : Function.Injective (@number J _ n c) := by
  rintro ⟨x,g⟩ ⟨y,h⟩ he
  have hxy : x = y := Subtype.ext (funext fun i =>
    congrArg Sigma.fst (DFunLike.congr_fun he i))
  subst y
  have hgh : g = h := by
    funext j
    ext i : 1
    obtain ⟨i,rfl⟩ := i
    have hh := DFunLike.congr_fun he i
    rw [number_apply,number_apply] at hh
    exact eq_of_heq (Sigma.mk.inj hh).2
  rw [hgh]

omit [Fintype J] [DecidableEq J] in
def labels (c : J → ℕ) (j : J) : Fin (c j) ≃ {z : Letters c // z.1 = j} :=
  Equiv.ofBijective (fun i => ⟨⟨j,i⟩,rfl⟩) (by
    constructor
    · intro a b he
      exact eq_of_heq (Sigma.mk.inj (congrArg Subtype.val he)).2
    · rintro ⟨⟨a,i⟩,rfl⟩
      exact ⟨i,rfl⟩)

omit [Fintype J] [DecidableEq J] in
def index (e : Fin n ≃ Letters c) (j : J) : {i // (e i).1 = j} ≃ Fin (c j) :=
  (e.subtypeEquivOfSubtype (p := fun z => z.1 = j)).trans (labels c j).symm

omit [Fintype J] in
theorem number_surj : Function.Surjective (@number J _ n c) := by
  intro e
  let w := fun i => (e i).1
  have hw : hist w = c := by
    funext j
    have h := Fintype.card_congr (index e j)
    rw [Fintype.card_fin,Fintype.card_subtype] at h
    exact h
  refine ⟨⟨⟨w,hw⟩,index e⟩,?_⟩
  ext i : 1
  rw [number_apply]
  change Sigma.mk (e i).1 ((labels c (e i).1).symm ⟨e i,rfl⟩) = e i
  exact congrArg Subtype.val ((labels c (e i).1).apply_symm_apply ⟨e i,rfl⟩)

theorem count (h : ∑ j, c j = n) :
    Fintype.card (Words n c) * (∏ j, (c j).factorial) = n.factorial := by
  let e : Letters c ≃ Fin n := Fintype.equivFinOfCardEq (by simp [Letters,Fintype.card_sigma,h])
  have ht (w : Words n c) (j) : Fintype.card {i // w.val i = j} = c j := by
    rw [Fintype.card_subtype]
    exact congrFun w.property j
  have he (w : Words n c) : Fintype.card (Tags w) = ∏ j, (c j).factorial := by
    unfold Tags
    rw [Fintype.card_pi]
    refine prod_congr rfl fun j _ => ?_
    rw [Fintype.card_equiv (Fintype.equivFinOfCardEq (ht w j)),ht]
  have hh := Fintype.card_congr (Equiv.ofBijective (@number J _ n c) ⟨number_inj,number_surj⟩)
  simpa only [Fintype.card_sigma,he,sum_const,card_univ,smul_eq_mul,
    Fintype.card_equiv e.symm,Fintype.card_fin] using hh

end Competing.Word
