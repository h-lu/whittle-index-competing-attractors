module
public import Solutions.Queue.Binary

/-! Primitive recursion on the actual tape data, including the length
guards and the leading-one convention. -/
@[expose] public section
set_option autoImplicit false
open Competing.Alg
namespace Competing.Alg
variable {X B C : Type} [Primcodable X] [Primcodable B] [Primcodable C]

theorem PR.direct {f : X → B} (hf : PR id f) : Primrec f := by
  obtain ⟨g,hg,he⟩ := hf
  exact hg.of_eq he

theorem direct {f : X → B} (hf : Primrec f) : PR id f := ⟨f,hf,fun _ => rfl⟩
theorem Test.direct {p : X → Prop} (hp : Test id p) : PrimrecPred p := by
  obtain ⟨q,hq,he⟩ := hp
  exact hq.of_eq he

theorem PR.bind {o : X → Option B} {f : X → B → Option C} (ho : PR id o)
    (hf : PR (id : X × B → _) (fun p => f p.1 p.2)) :
    PR id (fun x => (o x).bind (f x)) :=
  Alg.direct (Primrec.option_bind ho.direct (g := f) (Primrec₂.mk hf.direct))

theorem PR.casesO {o : X → Option B} {f : X → B → C} {e : X → C}
    (ho : PR id o) (he : PR id e)
    (hf : PR (id : X × B → _) (fun p => f p.1 p.2)) :
    PR id (fun x => Option.casesOn (motive := fun _ => C) (o x) (e x) (f x)) :=
  Alg.direct (Primrec.option_casesOn ho.direct he.direct (g := f) (Primrec₂.mk hf.direct))

variable {U Y : Type} [Primcodable U] {u : Y → U}
theorem PR.some {f : Y → B} (hf : PR u f) : PR u (fun y => Option.some (f y)) :=
  hf.map Primrec.option_some
theorem PR.append {l r : Y → List B} (hl : PR u l) (hr : PR u r) :
    PR u (fun y => l y ++ r y) := hl.bin hr Primrec.list_append
theorem PR.len {l : Y → List B} (hl : PR u l) : PR u (fun y => (l y).length) :=
  hl.map Primrec.list_length
theorem PR.rep {n : Y → ℕ} (hn : PR u n) (b : B) :
    PR u (fun y => List.replicate (n y) b) :=
  ((hn.map Primrec.list_range).listMap (Primrec.const b)).congr fun _ => by
    simp [List.map_const']
theorem PR.beq [DecidableEq B] {f g : Y → B} (hf : PR u f) (hg : PR u g) :
    PR u (fun y => f y == g y) := (hf.eq hg).bool

/-- One strictly decreasing recursive argument, with a default at rank zero. -/
theorem decrease (f : X → B) {m : X → ℕ} {d : X → X} {g : X → B → B} (b : B)
    (hm : Primrec m) (hd : Primrec d) (hg : Primrec₂ g)
    (hlt : ∀ x, m x ≠ 0 → m (d x) < m x)
    (h : ∀ x, f x = g x (if m x = 0 then b else f (d x))) : Primrec f := by
  let l : X → List X := fun x => if m x = 0 then [] else [d x]
  have hl : Primrec l := Primrec.ite (Primrec.eq.comp hm (Primrec.const 0))
    (Primrec.const []) (Primrec.list_cons.comp hd (Primrec.const []))
  refine Primrec.nat_omega_rec' f (g := fun x r => some (g x (r.getD 0 b))) hm hl
    (Primrec₂.mk (Primrec.option_some.comp (hg.comp Primrec.fst
      ((Primrec.list_getD b).comp Primrec.snd (Primrec.const 0))))) ?_ ?_
  · intro x y hy
    unfold l at hy
    split at hy
    · contradiction
    · rename_i hn
      rw [List.mem_singleton.mp hy]
      exact hlt _ hn
  intro x
  conv => rhs; rw [h x]
  by_cases hn : m x = 0 <;> simp [l,hn,List.getD]

theorem recSteps (f : X → ℕ → B) (init : X → B) (step : X → ℕ × B → B)
    (hi : Primrec init) (hs : Primrec₂ step)
    (hz : ∀ x, f x 0 = init x) (hn : ∀ x n, f x (n+1) = step x (n,f x n)) :
    Primrec₂ f := by
  refine Primrec₂.mk (((Primrec.nat_rec hi hs).comp Primrec.fst Primrec.snd).of_eq ?_)
  rintro ⟨x,n⟩
  induction n with
  | zero => exact (hz _).symm
  | succ n ih =>
    dsimp at ih ⊢
    rw [ih,hn]

end Competing.Alg
namespace Competing.Tape

theorem toDigit : Primrec Bool.toNat :=
  (Primrec.cond Primrec.id (Primrec.const 1) (Primrec.const 0)).of_eq fun b => by cases b <;> rfl

theorem pr_numeral : Primrec numeral :=
  Primrec.list_foldl (h := fun _ (v : ℕ × Bool) => 2*v.1 + v.2.toNat) Primrec.id (Primrec.const 0)
    (Primrec₂.mk (Primrec.nat_add.comp
      (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.fst.comp Primrec.snd))
      (toDigit.comp (Primrec.snd.comp Primrec.snd))))

theorem pr_raw : Primrec raw := by
  refine decrease raw (g := fun n w => if n = 0 then [] else w ++ [n%2 == 1]) []
    Primrec.id (Primrec.nat_div.comp Primrec.id (Primrec.const 2)) (Primrec₂.mk ?_)
    (fun n hn => by dsimp at *; omega) ?_
  · have p := PR.input (id : ℕ × Bits → _)
    exact ((p.fst.eq (.const 0)).ite (.const []) (p.snd.append
      (((p.fst.bin (.const 2) Primrec.nat_mod).beq (.const 1)).cons (.const [])))).direct
  intro n
  by_cases h : n = 0
  · simp [h]
  simp [h,raw_pos (Nat.pos_of_ne_zero h)]

theorem pr_bits : Primrec bits :=
  Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const 0)) (Primrec.const [false]) pr_raw

theorem pr_frame : Primrec frame :=
  (((direct pr_bits).len.rep true).append ((PR.const false).cons (direct pr_bits))).direct

theorem pr_readNat : Primrec readNat := by
  have w := PR.input (id : Bits → _)
  have k := (w.map (Primrec.list_takeWhile Primrec.id)).len
  have len := ((PR.const 2).nmul k).nadd (.const 1)
  have body := k.bin ((k.nadd (.const 1)).bin w Primrec.list_drop) Primrec.list_take
  have n := body.map pr_numeral
  have check := (((PR.const 0).nlt k).and (len.nle w.len)).and ((n.map pr_bits).eq body)
  refine (check.ite ((n.pair (len.bin w Primrec.list_drop)).some) (.const none)).direct.of_eq ?_
  intro x
  simp [readNat,guard]
  split_ifs <;> simp_all

end Competing.Tape
