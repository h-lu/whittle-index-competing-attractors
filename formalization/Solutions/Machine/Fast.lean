module
public import Solutions.Machine.Scale

/-! Synthesis relation for one uniform finite circuit on an indexed
family of inputs. Bound exponents do not depend on the index. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Function
namespace Competing.Calendar.Machine

variable {I J : Type} {p : Scale I} {a b : I → ℕ}
variable {X Y Z W : Type} [Reg X] [Reg Y] [Reg Z] [Reg W]
variable {x : I → X} {y : I → Y} {z : I → Z}

def Fast (p : Scale I) (x : I → X) (y : I → Y) :=
  ∃ (D : Device X Y) (k : ℕ), ∀ i, D.Result (x i) (p i^k) (y i)

theorem Scale.power (p : Scale I) (k : ℕ) : Small p (fun i => p i^k) :=
  ⟨k,fun _ => le_rfl⟩

theorem Simple.fast {f : X → Y} (hf : Simple f) (p : Scale I) (x : I → X) :
    Fast p x (fun i => f (x i)) :=
  ⟨.pure hf,0,fun i => (Device.instant hf (x i)).later (Nat.zero_le _)⟩

namespace Fast

theorem id (p : Scale I) (x : I → X) : Fast p x x := Simple.id.fast p x

theorem fst {x : I → X × Y} : Fast p x (fun i => (x i).1) := Simple.fst.fast p x
theorem snd {x : I → X × Y} : Fast p x (fun i => (x i).2) := Simple.snd.fast p x

theorem congr (h : Fast p x y) {y' : I → Y} (he : ∀ i, y i = y' i) : Fast p x y' :=
  funext he ▸ h

theorem pack {D : Device X Y} (ha : Small p a) (h : ∀ i, D.Result (x i) (a i) (y i)) :
    Fast p x y := by
  obtain ⟨k,hk⟩ := ha
  exact ⟨D,k,fun i => (h i).later (hk i)⟩

theorem pull (h : Fast p x y) (e : J → I) :
    Fast (p.pull e) (fun j => x (e j)) (fun j => y (e j)) := by
  obtain ⟨D,k,hk⟩ := h
  exact ⟨D,k,fun j => hk (e j)⟩

theorem map {f : Y → Z} (h : Fast p x y) (hf : Simple f) :
    Fast p x (fun i => f (y i)) := by
  obtain ⟨D,k,hk⟩ := h
  exact ⟨D.map hf,k,fun i => (hk i).map hf⟩

theorem thenRun (h : Fast p x y) (g : Fast p y z) : Fast p x z := by
  obtain ⟨D,k,hk⟩ := h
  obtain ⟨E,l,hl⟩ := g
  exact pack ((p.power k).add (p.power l)) (fun i => (hk i).serial (hl i))

theorem pair (h : Fast p x y) (g : Fast p x z) : Fast p x (fun i => (y i,z i)) := by
  obtain ⟨D,k,hk⟩ := h
  obtain ⟨E,l,hl⟩ := g
  exact ⟨D.pair E,max k l,fun i => ((hk i).later (p.large i (le_max_left k l))).pair
    ((hl i).later (p.large i (le_max_right k l)))⟩

theorem left {y : I → Y × Z} (h : Fast p x y) : Fast p x (fun i => (y i).1) :=
  h.map Simple.fst

theorem right {y : I → Y × Z} (h : Fast p x y) : Fast p x (fun i => (y i).2) :=
  h.map Simple.snd

theorem branch {b : I → Bool} {z : I → Y} (hb : Fast p x b) (hy : Fast p x y)
    (hz : Fast p x z) : Fast p x (fun i => if b i then y i else z i) :=
  (hb.pair (hy.pair hz)).map (Simple.fst.branch Simple.snd.left Simple.snd.right)

theorem nat (k : ℕ) : Fast p x (fun _ => k) := (Simple.nat k).fast p x
theorem inc (ha : Fast p x a) : Fast p x (fun i => a i+1) := ha.map Simple.id.inc
theorem dec (ha : Fast p x a) : Fast p x (fun i => a i-1) := ha.map Simple.id.dec
theorem pos (ha : Fast p x a) : Fast p x (fun i => decide (0 < a i)) := ha.map Simple.id.pos
theorem zero (ha : Fast p x a) : Fast p x (fun i => decide (a i = 0)) := ha.map Simple.id.zero
theorem bool (k : Bool) : Fast p x (fun _ => k) := (Simple.bool k).fast p x
theorem flip {y : I → Bool} (h : Fast p x y) : Fast p x (fun i => !(y i)) := h.map Simple.id.flip
theorem both {y z : I → Bool} (h : Fast p x y) (g : Fast p x z) :
    Fast p x (fun i => y i && z i) := (h.pair g).map (Simple.fst.both Simple.snd)
theorem either {y z : I → Bool} (h : Fast p x y) (g : Fast p x z) :
    Fast p x (fun i => y i || z i) := (h.pair g).map (Simple.fst.either Simple.snd)

end Fast
end Competing.Calendar.Machine
