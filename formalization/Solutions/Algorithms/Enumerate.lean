module
public import Solutions.Algorithms.Uniform

/-! Uniform enumeration and dependent bounded quantification.
The state space may vary with the input. Only its named elements are used. -/
@[expose] public section
set_option autoImplicit false
open Encodable Finset
open scoped Classical
namespace Competing.Alg
variable {X U B C : Type} [Primcodable U] [Primcodable B] [Primcodable C]
  {u : X → U} {I : X → Type} {code : ∀ x, I x → B}

def Enum (u : X → U) {I : X → Type} (code : ∀ x, I x → B) : Prop :=
  ∃ l : ∀ x, List (I x), PR u (fun x => (l x).map (code x)) ∧
    (∀ x, (l x).Nodup) ∧ ∀ x i, i ∈ l x

def Over (u : X → U) {I : X → Type} (code : ∀ x, I x → B) (f : ∀ x, I x → C) : Prop :=
  ∀ {Y V : Type} [Primcodable V] {v : Y → V} (r : Y → X) (i : ∀ y, I (r y)),
    PR v (fun y => u (r y)) → PR v (fun y => code (r y) (i y)) →
    PR v (fun y => f (r y) (i y))

def CheckOver (u : X → U) {I : X → Type} (code : ∀ x, I x → B) (p : ∀ x, I x → Prop) : Prop :=
  ∀ {Y V : Type} [Primcodable V] {v : Y → V} (r : Y → X) (i : ∀ y, I (r y)),
    PR v (fun y => u (r y)) → PR v (fun y => code (r y) (i y)) →
    Test v (fun y => p (r y) (i y))

theorem over_iff {f : ∀ x, I x → C} :
    Over u code f ↔ PR (fun p : Σ x, I x => (u p.1,code p.1 p.2)) (fun p => f p.1 p.2) := by
  constructor
  · intro h
    exact h Sigma.fst Sigma.snd (PR.input _).fst (PR.input _).snd
  · intro h Y V _ v r i hu hi
    exact h.sub (fun y => ⟨r y,i y⟩) (hu.pair hi)

theorem over_check_iff {p : ∀ x, I x → Prop} :
    CheckOver u code p ↔ Test (fun a : Σ x, I x => (u a.1,code a.1 a.2)) (fun a => p a.1 a.2) := by
  constructor
  · intro h
    exact h Sigma.fst Sigma.snd (PR.input _).fst (PR.input _).snd
  · intro h Y V _ v r i hu hi
    exact h.sub (fun y => ⟨r y,i y⟩) (hu.pair hi)

theorem mapOver {l : ∀ x, List (I x)}
    (hl : PR u (fun x => (l x).map (code x))) {f : ∀ x, I x → C} (hf : Over u code f) :
    PR u (fun x => (l x).map (f x)) := by
  obtain ⟨a,ha,he⟩ := hl
  obtain ⟨b,hb,hb'⟩ := over_iff.mp hf
  refine ⟨_,Primrec.list_map ha (g := fun u x => b (u,x)) (Primrec₂.mk hb),fun x => ?_⟩
  rw [he,List.map_map]
  exact List.map_congr_left fun i _ => hb' ⟨x,i⟩

theorem list_sumQ : Primrec (List.sum : List ℚ → ℚ) := by
  refine (Primrec.list_foldr (h := fun _ p => p.1+p.2) Primrec.id (Primrec.const (0:ℚ))
    (Primrec₂.mk (addQ.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)))).of_eq
      fun _ => List.sum_eq_foldr.symm

theorem list_prodQ : Primrec (List.prod : List ℚ → ℚ) := by
  refine (Primrec.list_foldr (h := fun _ p => p.1*p.2) Primrec.id (Primrec.const (1:ℚ))
    (Primrec₂.mk (mulQ.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)))).of_eq
      fun _ => List.prod_eq_foldr.symm

namespace Enum

theorem renum (he : Enum u code) {f : ∀ x, I x → C} (hf : Over u code f) : Enum u f := by
  obtain ⟨l,hl,hn,h⟩ := he
  exact ⟨l,mapOver hl hf,hn,h⟩

theorem all (he : Enum u code) {p : ∀ x, I x → Prop} (hp : CheckOver u code p) :
    Test u (fun x => ∀ i, p x i) := by
  obtain ⟨l,⟨a,ha,h⟩,_,hl⟩ := he
  obtain ⟨b,hb,hb'⟩ := over_check_iff.mp hp
  let g := fun a c => decide (b (a,c))
  have hg : Primrec₂ g := Primrec₂.mk hb.decide
  refine ⟨_,Primrec.eq.comp (Primrec.list_all ha hg) (Primrec.const true),fun x => ?_⟩
  rw [h,List.all_eq_true]
  constructor
  · intro hh i
    exact (hb' ⟨x,i⟩).mp (of_decide_eq_true (hh _ (List.mem_map_of_mem (hl x i))))
  · intro hh c hc
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hc
    exact decide_eq_true ((hb' ⟨x,i⟩).mpr (hh i))

theorem ex (he : Enum u code) {p : ∀ x, I x → Prop} (hp : CheckOver u code p) :
    Test u (fun x => ∃ i, p x i) := by
  have h : CheckOver u code (fun x i => ¬ p x i) :=
    fun r i hu hi => (hp r i hu hi).not
  exact (he.all (p := fun x i => ¬ p x i) @h).not.congr fun x => by simp

variable [∀ x, Fintype (I x)]

theorem sumQ (he : Enum u code) {f : ∀ x, I x → ℚ} (hf : Over u code f) :
    PR u (fun x => ∑ i, f x i) := by
  obtain ⟨l,hl,hn,h⟩ := he
  refine ((mapOver hl hf).map list_sumQ).congr fun x => ?_
  rw [← List.sum_toFinset _ (hn x), show (l x).toFinset = univ by ext; simp [h]]

theorem prodQ (he : Enum u code) {f : ∀ x, I x → ℚ} (hf : Over u code f) :
    PR u (fun x => ∏ i, f x i) := by
  obtain ⟨l,hl,hn,h⟩ := he
  refine ((mapOver hl hf).map list_prodQ).congr fun x => ?_
  rw [← List.prod_toFinset _ (hn x), show (l x).toFinset = univ by ext; simp [h]]

theorem sumNat (he : Enum u code) {f : ∀ x, I x → ℕ} (hf : Over u code f) :
    PR u (fun x => ∑ i, f x i) := by
  obtain ⟨l,hl,hn,h⟩ := he
  have hs : Primrec (List.sum : List ℕ → ℕ) := Primrec.list_sum Primrec.id
  refine ((mapOver hl hf).map hs).congr fun x => ?_
  rw [← List.sum_toFinset _ (hn x), show (l x).toFinset = univ by ext; simp [h]]

end Enum

theorem finCodes (n : ℕ) : (List.finRange n).map Fin.val = List.range n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.finRange_succ_last,List.map_append,List.map_map,List.range_succ]
    exact congrArg (· ++ [n]) ih

theorem PR.enumFin {n : X → ℕ} (hn : PR u n) :
    Enum u (I := fun x => Fin (n x)) (fun _ => Fin.val) :=
  ⟨fun x => List.finRange (n x),(hn.map Primrec.list_range).congr fun x => (finCodes (n x)).symm,
    fun _ => List.nodup_finRange _,fun _ => List.mem_finRange⟩

theorem PR.ofFn {n : X → ℕ} (hn : PR u n) {f : ∀ x, Fin (n x) → C}
    (hf : Over u (I := fun x => Fin (n x)) (fun _ => Fin.val) f) :
    PR u (fun x => List.ofFn (f x)) := by
  simp only [List.ofFn_eq_map]
  exact mapOver ((hn.map Primrec.list_range).congr fun x => (finCodes (n x)).symm) hf

theorem enumBool (u : X → U) : Enum u (I := fun _ => Bool) (fun _ => id) :=
  ⟨fun _ => [false,true],PR.const _,fun _ => by simp,fun _ i => by cases i <;> simp⟩

end Competing.Alg
