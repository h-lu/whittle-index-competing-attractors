module
public import Solutions.Algorithms.Search
public import Solutions.Algorithms.Enumerate

/-! A rational table is searched as data, never supplied as a premise.
Selectors for hard and single-arm optimization maximize over every action.
For policy evaluation only the prescribed order is admissible. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Encodable Finset
open scoped Classical
namespace Competing.Alg
variable {I J B C X U : Type} [Primcodable B] [Primcodable C] [Primcodable U]

def lookup (key : I → B) (l : List ℚ) (i : I) := l.getD (encode (key i)) 0

theorem represent [Fintype I] {key : I → B} (hk : Function.Injective key) (f : I → ℚ) :
    ∃ l : List ℚ, lookup key l = f := by
  let g := fun i => encode (key i)
  let h := Function.extend g f (fun _ => 0)
  let N := univ.sup g + 1
  have hg : Function.Injective g := encode_injective.comp hk
  refine ⟨List.ofFn (fun i : Fin N => h i.val),?_⟩
  funext i
  have hi : g i < N := Nat.lt_succ_of_le (le_sup (mem_univ i))
  change (List.ofFn (fun i : Fin N => h i.val)).getD (g i) 0 = f i
  rw [List.getD_eq_getElem?_getD,List.getElem?_ofFn,dite_eq_left hi]
  exact hg.extend_apply f (fun _ => 0) i

theorem Enum.sub {S : X → Type} {u : X → U} {k : ∀ x, S x → B}
    (he : Enum u k) {Y V : Type} [Primcodable V] {v : Y → V}
    (r : Y → X) (hr : PR v (fun y => u (r y))) :
    Enum v (I := fun y => S (r y)) (fun y => k (r y)) := by
  obtain ⟨l,hl,hn,h⟩ := he
  exact ⟨fun y => l (r y),hl.sub r hr,fun y => hn _,fun y => h _⟩

structure Problem (I J : Type) where
  row : I → J → I → ℚ
  reward : I → J → ℚ
  allowed : I → J → Prop

namespace Problem
variable [Fintype I]

def offer (D : Problem I J) (h : I → ℚ) (i : I) (a : J) :=
  D.reward i a + ∑ j, D.row i a j * h j

def Cert (D : Problem I J) (v : ℚ) (h : I → ℚ) :=
  ∀ i, (∃ a, D.allowed i a ∧ v + h i = D.offer h i a) ∧
       ∀ a, D.allowed i a → D.offer h i a ≤ v + h i

end Problem

variable {S A : X → Type} {u : X → U} {k : ∀ x, S x → B} {a : ∀ x, A x → C}
  {D : ∀ x, Problem (S x) (A x)}

structure Runnable (u : X → U) {S A : X → Type} (k : ∀ x, S x → B) (a : ∀ x, A x → C)
    (D : ∀ x, Problem (S x) (A x)) : Prop where
  inj : ∀ x, Function.Injective (k x)
  states : Enum u k
  actions : Enum u a
  row : ∀ {Y V : Type} [Primcodable V] {v : Y → V} (r : Y → X)
    (i : ∀ y, S (r y)) (b : ∀ y, A (r y)) (j : ∀ y, S (r y)),
    PR v (fun y => u (r y)) → PR v (fun y => k _ (i y)) →
    PR v (fun y => a _ (b y)) → PR v (fun y => k _ (j y)) →
    PR v (fun y => (D (r y)).row (i y) (b y) (j y))
  reward : ∀ {Y V : Type} [Primcodable V] {v : Y → V} (r : Y → X)
    (i : ∀ y, S (r y)) (b : ∀ y, A (r y)),
    PR v (fun y => u (r y)) → PR v (fun y => k _ (i y)) →
    PR v (fun y => a _ (b y)) → PR v (fun y => (D (r y)).reward (i y) (b y))
  allowed : ∀ {Y V : Type} [Primcodable V] {v : Y → V} (r : Y → X)
    (i : ∀ y, S (r y)) (b : ∀ y, A (r y)),
    PR v (fun y => u (r y)) → PR v (fun y => k _ (i y)) →
    PR v (fun y => a _ (b y)) → Test v (fun y => (D (r y)).allowed (i y) (b y))

namespace Runnable
variable [∀ x, Fintype (S x)] (H : Runnable u k a D)
include H

theorem offer {Y V : Type} [Primcodable V] {v : Y → V} (r : Y → X)
    (i : ∀ y, S (r y)) (b : ∀ y, A (r y)) {l : Y → List ℚ}
    (hu : PR v (fun y => u (r y))) (hi : PR v (fun y => k _ (i y)))
    (hb : PR v (fun y => a _ (b y))) (hl : PR v l) :
    PR v (fun y => (D (r y)).offer (lookup (k (r y)) (l y)) (i y) (b y)) := by
  apply (H.reward r i b hu hi hb).add
  apply (H.states.sub r hu).sumQ
  intro Z W _ w s j hw hj
  exact (H.row (r ∘ s) (fun z => i (s z)) (fun z => b (s z)) j
    (hu.sub s hw) (hi.sub s hw) (hb.sub s hw) hj).mul ((hl.sub s hw).get hj.enc 0)

abbrev Table := ℚ × List ℚ

theorem check {Y V : Type} [Primcodable V] {v : Y → V} (r : Y → X) {t : Y → Table}
    (hu : PR v (fun y => u (r y))) (ht : PR v t) :
    Test v (fun y => (D (r y)).Cert (t y).1 (lookup (k (r y)) (t y).2)) := by
  unfold Problem.Cert
  apply (H.states.sub r hu).all
  intro Z W _ w s i hw hi
  have h := hu.sub s hw
  have htv := ht.sub s hw
  have hv := htv.fst.add (htv.snd.get hi.enc 0)
  have he := H.actions.sub (r ∘ s) h
  apply Test.and
  · apply he.ex
    intro Z' W' _ w' j b hj hb
    let r' := (r ∘ s) ∘ j
    have ho := H.offer r' (fun z => i (j z)) b
      (h.sub j hj) (hi.sub j hj) hb (htv.snd.sub j hj)
    exact (H.allowed r' (fun z => i (j z)) b (h.sub j hj) (hi.sub j hj) hb).and
      ((hv.sub j hj).eq ho)
  · apply he.all
    intro Z' W' _ w' j b hj hb
    let r' := (r ∘ s) ∘ j
    have ho := H.offer r' (fun z => i (j z)) b
      (h.sub j hj) (hi.sub j hj) hb (htv.snd.sub j hj)
    exact (H.allowed r' (fun z => i (j z)) b (h.sub j hj) (hi.sub j hj) hb).imp
      (ho.le (hv.sub j hj))

theorem machine (complete : ∀ x, ∃ v h, (D x).Cert v h) :
    ∃ c : Program, ∀ x, ∃ v h, (D x).Cert v h ∧ Prints c (u x) (nameQ v) := by
  let ok := fun x (t : Table) => (D x).Cert t.1 (lookup (k x) t.2)
  have hc : Test (pairInput u) (fun p : X × Table => ok p.1 p.2) :=
    H.check Prod.fst (PR.input (pairInput u)).fst (PR.input (pairInput u)).snd
  have ht : ∀ x, ∃ t, ok x t := by
    intro x
    obtain ⟨v,h,hh⟩ := complete x
    obtain ⟨l,hl⟩ := represent (H.inj x) h
    exact ⟨(v,l),by simpa only [ok,hl] using hh⟩
  obtain ⟨c,hc'⟩ := terminating ok (fun _ t => nameQ t.1) hc
    (PR.input (pairInput u)).snd.fst.qname ht
  refine ⟨c,fun x => ?_⟩
  obtain ⟨t,h,h'⟩ := hc' x
  exact ⟨_,_,h,h'⟩

end Runnable
end Competing.Alg
