module
public import Solutions.Algorithms.Rational

/-! Uniform primitive recursive operations on promises. X need not
be encodable. Only the explicit data u x can be inspected by the program. -/
@[expose] public section
set_option autoImplicit false
open Encodable
open scoped Classical
namespace Competing.Alg
variable {X Y U V B C F : Type} [Primcodable U] [Primcodable V]
  [Primcodable B] [Primcodable C] [Primcodable F]

def PR (u : X → U) (f : X → B) : Prop :=
  ∃ g : U → B, Primrec g ∧ ∀ x, g (u x) = f x

def Test (u : X → U) (p : X → Prop) : Prop :=
  ∃ q : U → Prop, PrimrecPred q ∧ ∀ x, q (u x) ↔ p x

variable {u : X → U} {v : Y → V} {f : X → B} {g : X → C} {p q : X → Prop}

namespace PR
theorem input (u : X → U) : PR u u := ⟨_,Primrec.id,fun _ => rfl⟩
theorem const (b : B) : PR u (fun _ => b) := ⟨_,Primrec.const b,fun _ => rfl⟩

theorem congr (hf : PR u f) {h : X → B} (he : ∀ x, f x = h x) : PR u h :=
  funext he ▸ hf

theorem sub (hf : PR u f) (r : Y → X) (hr : PR v (fun y => u (r y))) :
    PR v (fun y => f (r y)) := by
  obtain ⟨a,ha,he⟩ := hf
  obtain ⟨b,hb,hb'⟩ := hr
  exact ⟨_,ha.comp hb,fun y => by rw [hb',he]⟩

theorem map (hf : PR u f) {k : B → C} (hk : Primrec k) : PR u (fun x => k (f x)) := by
  obtain ⟨a,ha,he⟩ := hf
  exact ⟨_,hk.comp ha,fun x => congrArg _ (he x)⟩

theorem bin (hf : PR u f) (hg : PR u g) {k : B → C → F} (hk : Primrec₂ k) :
    PR u (fun x => k (f x) (g x)) := by
  obtain ⟨a,ha,he⟩ := hf
  obtain ⟨b,hb,hb'⟩ := hg
  exact ⟨_,hk.comp ha hb,fun x => by rw [he,hb']⟩

theorem pair (hf : PR u f) (hg : PR u g) : PR u (fun x => (f x,g x)) :=
  hf.bin hg (Primrec₂.mk (Primrec.fst.pair Primrec.snd))

theorem fst {w : X → B × C} (hw : PR u w) : PR u (fun x => (w x).1) := hw.map Primrec.fst
theorem snd {w : X → B × C} (hw : PR u w) : PR u (fun x => (w x).2) := hw.map Primrec.snd
theorem enc (hf : PR u f) : PR u (fun x => encode (f x)) := hf.map Primrec.encode

theorem rel (hf : PR u f) (hg : PR u g) {k : B → C → Prop} (hk : PrimrecRel k) :
    Test u (fun x => k (f x) (g x)) := by
  obtain ⟨a,ha,he⟩ := hf
  obtain ⟨b,hb,hb'⟩ := hg
  exact ⟨_,hk.comp ha hb,fun x => by rw [he,hb']⟩

theorem eq (hf : PR u f) {h : X → B} (hh : PR u h) :
    Test u (fun x => f x = h x) := hf.rel hh Primrec.eq

theorem cond {b : X → Bool} (hb : PR u b) (hf : PR u f) {h : X → B} (hh : PR u h) :
    PR u (fun x => bif b x then f x else h x) := by
  obtain ⟨a,ha,he⟩ := hf
  obtain ⟨d,hd,hd'⟩ := hb
  obtain ⟨c,hc,hc'⟩ := hh
  exact ⟨_,Primrec.cond hd ha hc,fun x => by rw [hd',he,hc']⟩

theorem decode {n : X → ℕ} (hn : PR u n) (b : B) :
    PR u (fun x => (Encodable.decode (n x)).getD b) :=
  (hn.map Primrec.decode).bin (const b) Primrec.option_getD

theorem unenc (hf : PR u (fun x => encode (f x))) (b : B) : PR u f :=
  (hf.decode b).congr fun _ => by simp

theorem get {l : X → List B} {n : X → ℕ} (hl : PR u l) (hn : PR u n) (b : B) :
    PR u (fun x => (l x).getD (n x) b) := hl.bin hn (Primrec.list_getD b)

theorem cons {l : X → List B} (hf : PR u f) (hl : PR u l) :
    PR u (fun x => f x :: l x) := hf.bin hl Primrec.list_cons

theorem listMap {l : X → List B} (hl : PR u l) {k : B → C} (hk : Primrec k) :
    PR u (fun x => (l x).map k) := by
  obtain ⟨a,ha,he⟩ := hl
  exact ⟨_,Primrec.list_map ha (g := fun _ => k) (Primrec₂.mk (hk.comp Primrec.snd)),
    fun x => by rw [he]⟩

theorem getFn {n : X → ℕ} {a : ∀ x, Fin (n x) → B} {i : ∀ x, Fin (n x)}
    (ha : PR u (fun x => List.ofFn (a x))) (hi : PR u (fun x => (i x).val)) (b : B) :
    PR u (fun x => a x (i x)) := by
  refine (ha.get hi b).congr fun x => ?_
  simp [List.getD,(i x).isLt]

theorem nadd {m n : X → ℕ} (hm : PR u m) (hn : PR u n) :
    PR u (fun x => m x + n x) := hm.bin hn Primrec.nat_add
theorem nsub {m n : X → ℕ} (hm : PR u m) (hn : PR u n) :
    PR u (fun x => m x - n x) := hm.bin hn Primrec.nat_sub
theorem nmul {m n : X → ℕ} (hm : PR u m) (hn : PR u n) :
    PR u (fun x => m x * n x) := hm.bin hn Primrec.nat_mul
theorem nle {m n : X → ℕ} (hm : PR u m) (hn : PR u n) :
    Test u (fun x => m x ≤ n x) := hm.rel hn Primrec.nat_le
theorem nlt {m n : X → ℕ} (hm : PR u m) (hn : PR u n) :
    Test u (fun x => m x < n x) := hm.rel hn Primrec.nat_lt
theorem rat {n : X → ℕ} (hn : PR u n) : PR u (fun x => (n x : ℚ)) := hn.map natQ
theorem qname {r : X → ℚ} (hr : PR u r) : PR u (fun x => nameQ (r x)) := hr.map name
theorem qread {r : X → QCode} (hr : PR u r) : PR u (fun x => readQ (r x)) := hr.map read
theorem unname {r : X → ℚ} (hr : PR u (fun x => nameQ (r x))) : PR u r :=
  hr.qread.congr fun _ => read_name _
variable {a c : X → ℚ}
theorem add (ha : PR u a) (hc : PR u c) : PR u (fun x => a x + c x) := ha.bin hc addQ
theorem minus (ha : PR u a) (hc : PR u c) : PR u (fun x => a x - c x) := ha.bin hc subQ
theorem mul (ha : PR u a) (hc : PR u c) : PR u (fun x => a x * c x) := ha.bin hc mulQ
theorem div (ha : PR u a) (hc : PR u c) : PR u (fun x => a x / c x) := ha.bin hc divQ
theorem le (ha : PR u a) (hc : PR u c) : Test u (fun x => a x ≤ c x) := ha.rel hc leQ
theorem lt (ha : PR u a) (hc : PR u c) : Test u (fun x => a x < c x) := ha.rel hc ltQ
end PR

namespace Test

theorem congr (hp : Test u p) (h : ∀ x, p x ↔ q x) : Test u q := by
  obtain ⟨a,ha,he⟩ := hp
  exact ⟨a,ha,fun x => (he x).trans (h x)⟩

theorem sub (hp : Test u p) (r : Y → X) (hr : PR v (fun y => u (r y))) :
    Test v (fun y => p (r y)) := by
  obtain ⟨a,ha,he⟩ := hp
  obtain ⟨b,hb,hb'⟩ := hr
  exact ⟨_,ha.comp hb,fun y => by rw [hb',he]⟩

theorem and (hp : Test u p) (hq : Test u q) : Test u (fun x => p x ∧ q x) := by
  obtain ⟨a,ha,he⟩ := hp
  obtain ⟨b,hb,hb'⟩ := hq
  exact ⟨_,ha.and hb,fun x => by rw [he,hb']⟩

theorem or (hp : Test u p) (hq : Test u q) : Test u (fun x => p x ∨ q x) := by
  obtain ⟨a,ha,he⟩ := hp
  obtain ⟨b,hb,hb'⟩ := hq
  exact ⟨_,ha.or hb,fun x => by rw [he,hb']⟩

theorem not (hp : Test u p) : Test u (fun x => ¬p x) := by
  obtain ⟨a,ha,he⟩ := hp
  exact ⟨_,ha.not,fun x => by rw [he]⟩

theorem imp (hp : Test u p) (hq : Test u q) : Test u (fun x => p x → q x) :=
  (hp.not.or hq).congr fun _ => or_iff_not_imp_left.trans (by simp)

theorem ite [DecidablePred p] (hp : Test u p) (hf : PR u f) {h : X → B} (hh : PR u h) :
    PR u (fun x => if p x then f x else h x) := by
  obtain ⟨a,ha,he⟩ := hf
  obtain ⟨d,hd,hd'⟩ := hp
  obtain ⟨c,hc,hc'⟩ := hh
  exact ⟨_,Primrec.ite hd ha hc,fun x => by simp only [hd',he,hc']⟩

theorem bool [DecidablePred p] (hp : Test u p) : PR u (fun x => decide (p x)) := by
  obtain ⟨a,ha,he⟩ := hp
  exact ⟨_,ha.decide,fun x => by simp only [he]⟩

end Test
end Competing.Alg
