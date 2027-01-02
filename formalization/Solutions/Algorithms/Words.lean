module
public import Solutions.Algorithms.Enumerate

/-! Exact enumeration of finite words and of a decidably restricted family. -/
@[expose] public section
set_option autoImplicit false
open scoped Classical
namespace Competing.Alg

variable {T : Type}

def words (l : List T) : (n : ℕ) → List (Fin n → T)
  | 0 => [Fin.elim0]
  | n+1 => l.flatMap fun a =>
      (words l n).map fun v => Fin.cons (α := fun _ => T) a v

theorem words_all {l : List T} (hl : ∀ a, a ∈ l) (n : ℕ) (v : Fin n → T) :
    v ∈ words l n := by
  induction n with
  | zero => exact List.mem_singleton.mpr (funext fun i => i.elim0)
  | succ n ih =>
    rw [words]
    exact List.mem_flatMap.mpr ⟨v 0,hl _,List.mem_map.mpr
      ⟨Fin.tail v,ih _,Fin.cons_self_tail _⟩⟩

theorem words_nodup {l : List T} (hl : l.Nodup) (n : ℕ) : (words l n).Nodup := by
  induction n with
  | zero => simp [words]
  | succ n ih =>
    rw [words,List.nodup_flatMap]
    constructor
    · intro a _
      apply ih.map
      intro v w he
      exact funext fun i => by simpa using congrFun he i.succ
    · apply hl.pairwise_of_forall_ne
      intro a _ b _ hab
      apply List.disjoint_left.mpr
      intro v ha hb
      obtain ⟨w,_,rfl⟩ := List.mem_map.mp ha
      obtain ⟨z,_,hz⟩ := List.mem_map.mp hb
      exact hab (by simpa using (congrFun hz 0).symm)

variable {B C X U : Type} [Primcodable B] [Primcodable C] [Primcodable U]
  {u : X → U} {I J : X → Type} {code : ∀ x, I x → B}

def extend (l : List B) (v : List (List B)) : List (List B) :=
  l.flatMap fun a => v.map (List.cons a)

theorem extend_pr : Primrec₂ (extend (B := B)) := by
  apply Primrec₂.mk
  refine Primrec.list_flatMap Primrec.fst
    (g := fun (p : List B × List (List B)) a => p.2.map (List.cons a)) (Primrec₂.mk ?_)
  let g := fun (p : (List B × List (List B)) × B) (b : List B) => p.2 :: b
  have hg : Primrec₂ g := by
    apply Primrec₂.mk
    exact Primrec.list_cons.comp (Primrec.snd.comp Primrec.fst) Primrec.snd
  exact Primrec.list_map (Primrec.snd.comp Primrec.fst) hg

omit [Primcodable B] in
theorem map_words (l : List T) (c : T → B) (n : ℕ) :
    (words l n).map (fun v => List.ofFn fun i => c (v i)) =
    (extend (l.map c))^[n] [[]] := by
  induction n with
  | zero => simp [words]
  | succ n ih =>
    rw [words, List.map_flatMap,Function.iterate_succ_apply',← ih,extend,List.flatMap_map]
    apply congrArg (fun g => l.flatMap g)
    funext a
    rw [List.map_map,List.map_map]
    exact List.map_congr_left fun v _ => by simp [List.ofFn_succ]

theorem Enum.word (he : Enum u code) {n : X → ℕ} (hn : PR u n) :
    Enum u (I := fun x => Fin (n x) → I x)
      (fun x v => List.ofFn fun i => code x (v i)) := by
  obtain ⟨l,⟨g,hg,hg'⟩,hl,hm⟩ := he
  obtain ⟨k,hk,hk'⟩ := hn
  refine ⟨fun x => words (l x) (n x), ?_,fun x => words_nodup (hl x) _,fun x => words_all (hm x) _⟩
  refine ⟨_,Primrec.nat_iterate (h := fun v => extend (g v)) hk (Primrec.const [[]])
    (Primrec₂.mk (extend_pr.comp (hg.comp Primrec.fst) Primrec.snd)), fun x => ?_⟩
  simp only [hg',hk',map_words]

theorem Enum.equiv (he : Enum u code) (e : ∀ x, I x ≃ J x) :
    Enum u (I := J) (fun x j => code x ((e x).symm j)) := by
  obtain ⟨l,hl,hn,hm⟩ := he
  refine ⟨fun x => (l x).map (e x),hl.congr fun x => ?_,
    fun x => (hn x).map (e x).injective,fun x j => ?_⟩
  · simp [List.map_map,Function.comp_def]
  · exact List.mem_map.mpr ⟨_,hm x _,(e x).apply_symm_apply j⟩

omit [Primcodable B] in
theorem map_filter_codes (l : List T) (c : T → B) (p : T → Prop) [DecidablePred p]
    (q : B → Prop) [DecidablePred q] (hp : ∀ t, q (c t) ↔ p t) :
    (l.map c).flatMap (fun b => if q b then [b] else []) =
      (l.filter fun x => decide (p x)).map c := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    by_cases h : p a <;> simp [hp,h,ih]

theorem Enum.subtype (he : Enum u code) {p : ∀ x, I x → Prop} (hp : CheckOver u code p) :
    Enum u (I := fun x => {i // p x i}) (fun x i => code x i.1) := by
  obtain ⟨l,⟨a,ha,ha'⟩,hn,hl⟩ := he
  obtain ⟨b,hb,hb'⟩ := over_check_iff.mp hp
  let L := fun x => (l x).filter fun i => decide (p x i)
  have hL (x) : ∀ i ∈ L x, p x i := fun _ hi => of_decide_eq_true (List.mem_filter.mp hi).2
  refine ⟨fun x => (L x).attachWith (p x) (hL x),?_,
    fun x => List.nodup_attachWith.mpr ((hn x).filter _),fun x i =>
      (List.mem_attachWith _ _).mpr (List.mem_filter.mpr ⟨hl x _,decide_eq_true i.property⟩)⟩
  let g := fun u e => if b (u,e) then [e] else []
  have hg : Primrec₂ g := Primrec₂.mk (Primrec.ite hb
    (Primrec.list_cons.comp Primrec.snd (Primrec.const [])) (Primrec.const []))
  refine ⟨_,Primrec.list_flatMap ha hg,fun x => ?_⟩
  simp only [ha']
  rw [List.map_subtype (g := code x) (fun _ _ => rfl),List.unattach_attachWith]
  exact map_filter_codes (l x) (code x) (p x) (fun e => b (u x,e))
    (fun i => hb' ⟨x,i⟩)

end Competing.Alg
