module
public import Solutions.Rates.Scale

/-! Two potential functions with comparable cut minima differ, up to
one global offset, by at most the number of vertices times the error. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset
open scoped Classical
namespace Competing
variable {I : Type*} {L : Finset I} {r u : I → ℝ} {a : I → I → ℝ} {e : ℝ}

def Cut (L : Finset I) (a : I → I → ℝ) (u : I → ℝ) (e : ℝ) : Prop :=
  ∀ i ∈ L, ∀ j ∈ L, ∀ p : I → Prop, p i → ¬ p j →
    ∃ k ∈ L, ∃ l ∈ L, ¬ p k ∧ p l ∧ u k + a k l ≤ u i + a i j + e

theorem Cut.spread (h : Cut L a r e) (hu : Cut L a u 0) (he : 0 ≤ e)
    {x y} (hx : x ∈ L) (hy : y ∈ L) :
    r x - u x ≤ r y - u y + L.card*e := by
  let ok := fun S : Finset I => y ∈ S ∧ ∀ i ∈ S, r i - u i ≤ r y - u y + S.card*e
  let T := L.powerset.filter ok
  have h1 : ({y} : Finset I) ∈ T := by
    simp [T,ok,hy]; linarith
  obtain ⟨S,hs,hm⟩ := exists_max_image T Finset.card ⟨_,h1⟩
  obtain ⟨hs',hy',hb⟩ := mem_filter.mp hs
  have hsub := mem_powerset.mp hs'
  by_cases hin : x ∈ S
  · exact (hb x hin).trans (add_le_add_right (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (card_le_card hsub)) he) _)
  obtain ⟨⟨i,j⟩,hm',hle⟩ := exists_min_image (S ×ˢ (L \ S))
    (fun z => u z.1 + a z.1 z.2) ⟨(y,x),mem_product.mpr ⟨hy',mem_sdiff.mpr ⟨hx,hin⟩⟩⟩
  obtain ⟨hi,hj'⟩ := mem_product.mp hm'
  obtain ⟨hj,hjS⟩ := mem_sdiff.mp hj'
  obtain ⟨k,hk,l,hl,hkS,hlS,hv⟩ := h i (hsub hi) j hj (· ∈ S) hi hjS
  obtain ⟨m,hmL,n,hnL,hmS,hnS,hw⟩ := hu k hk l hl (· ∉ S) hkS (not_not.mpr hlS)
  have hc : u i + a i j ≤ u m + a m n :=
    hle (m,n) (mem_product.mpr ⟨not_not.mp hmS,mem_sdiff.mpr ⟨hnL,hnS⟩⟩)
  have ht : insert k S ∈ T := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hk hsub),
      mem_insert_of_mem hy',fun z hz => ?_⟩
    rw [card_insert_of_notMem hkS,Nat.cast_add,Nat.cast_one]
    rcases mem_insert.mp hz with rfl | hz
    · linarith [hb i hi]
    linarith [hb z hz]
  have hh := hm _ ht
  rw [card_insert_of_notMem hkS] at hh
  omega

namespace FinChain.Scale
variable {X : Type*} [Fintype X] [DecidableEq X] {Q : FinChain X} {μ : X → ℝ} {b : Budget}
  {c : X → X → ℝ} {M : ℝ} {S : X → Prop} {n t : ℕ}
  (h : Q.Scale μ b c M e S n t)
include h

theorem labels (f : I → X) (hf : ∀ i ∈ L, S (f i)) (hs : ∀ x, S x → ∃ i ∈ L, f i = x)
    (hd : ∀ i ∈ L, a i i = 0)
    (ha : ∀ i ∈ L, ∀ j ∈ L, |c (f i) (f j) - a i j| ≤ e) :
    Cut L a (fun i => Arm.negLog b (μ (f i))) (8*e) := by
  intro i hi j hj p hp hq
  let B := fun x => ∃ k ∈ L, p k ∧ f k = x
  have hb : B (f i) := ⟨i,hi,hp,rfl⟩
  have ha1 := abs_le.mp (ha i hi j hj)
  by_cases ht : B (f j)
  · obtain ⟨k,hk,hp',hk'⟩ := ht
    refine ⟨j,hj,k,hk,hq,hp',?_⟩
    have ha2 := abs_le.mp (ha j hj k hk)
    rw [hk'] at ha2
    have ha3 := abs_le.mp (ha j hj j hj)
    rw [hd j hj] at ha3
    linarith [h.transfer (f i) (f j),h.small.1]
  obtain ⟨x,y,hx,hx',hy,hr⟩ := h.reverse B hb (hf j hj) ht
  obtain ⟨k,hk,rfl⟩ := hs _ hx
  obtain ⟨l,hl,hp',rfl⟩ := hy
  exact ⟨k,hk,l,hl,fun hpk => hx' ⟨k,hk,hpk,rfl⟩,hp',by linarith [abs_le.mp (ha k hk l hl)]⟩

theorem arrive (y : X) (x : X) (hx : S x) (hc : c y x ≤ e) :
    ∃ z, S z ∧ Arm.negLog b (μ z) + c z y ≤ Arm.negLog b (μ y) + 7*e := by
  by_cases he : x = y
  · subst x
    exact ⟨y,hx,by linarith [h.small.1]⟩
  obtain ⟨z,w,hz,_,hw,hb⟩ := h.reverse (· = y) rfl hx he
  subst w
  exact ⟨z,hz,by linarith⟩

end FinChain.Scale
end Competing
