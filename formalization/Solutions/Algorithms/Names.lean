module
public import Solutions.Algorithms.Words

/-! Read exactly RationalArm.code, and enumerate the labelled model at variable d,N,K. -/
@[expose] public section
set_option autoImplicit false
open Encodable Finset
open scoped Classical
namespace Competing.Alg

abbrev ArmData := ℕ × List (List VecCode × VecCode)
def raw {d : ℕ} (A : RationalArm d) : ArmData :=
  (d,[false,true].map fun a => (List.ofFn fun i => vecCode (A.transition a i),vecCode (A.reward a)))

variable {d : ℕ} {b : Budget}

def popName (x : Pop d b) := List.ofFn fun i => (x i).val
def moveName (u : Move b) := List.ofFn (act u)

theorem popName_inj (d : ℕ) (b : Budget) : Function.Injective (@popName d b) := by
  intro x y h
  have e := List.ofFn_injective h
  exact funext fun i => Fin.ext (congrFun e i)

theorem moveName_inj (b : Budget) : Function.Injective (@moveName b) := by
  intro x y h
  have e := List.ofFn_injective h
  ext i
  simpa [act] using congrFun e i

def weight {n : ℕ} (f : Fin n → Bool) := ∑ i, if f i then (1:ℕ) else 0

theorem weight_card {n : ℕ} (f : Fin n → Bool) :
    weight f = (univ.filter fun i => f i).card := by simp [weight]

def moveEquiv (b : Budget) : {f : Fin b.N → Bool // weight f = b.K} ≃ Move b where
  toFun p := ⟨univ.filter fun i => p.val i,(weight_card p.val).symm.trans p.property⟩
  invFun a := ⟨act a,by rw [weight_card]; simpa [act] using a.property⟩
  left_inv p := by ext; simp [act]
  right_inv a := by ext; simp [act]

namespace PR
variable {X U : Type} [Primcodable U] {u : X → U} {n : X → ℕ}
  {A : ∀ x, RationalArm (n x)} {B : X → Budget}

theorem arm (ha : PR u (fun x => (A x).code)) : PR u (fun x => raw (A x)) :=
  PR.unenc (f := fun x => raw (A x)) ha default

theorem dim (ha : PR u (fun x => (A x).code)) : PR u n := ha.arm.fst

theorem branch (ha : PR u (fun x => (A x).code)) {a : X → Bool} (hc : PR u a) :
    PR u (fun x => (List.ofFn fun i => vecCode ((A x).transition (a x) i),
      vecCode ((A x).reward (a x)))) := by
  have h := ha.arm.snd
  refine (hc.cond (h.get (const 1) default) (h.get (const 0) default)).congr fun x => ?_
  cases a x <;> rfl

theorem vecEntry {f : ∀ x, QVec (n x)} (hf : PR u (fun x => vecCode (f x)))
    {i : ∀ x, Fin (n x)} (hi : PR u (fun x => (i x).val)) :
    PR u (fun x => f x (i x)) := by
  apply PR.unname
  exact PR.getFn (a := fun x j => nameQ (f x j)) hf hi default

theorem transition (ha : PR u (fun x => (A x).code)) {a : X → Bool} (hc : PR u a)
    {i j : ∀ x, Fin (n x)} (hi : PR u (fun x => (i x).val)) (hj : PR u (fun x => (j x).val)) :
    PR u (fun x => (A x).transition (a x) (i x) (j x)) := by
  apply PR.vecEntry _ hj
  exact (ha.branch hc).fst.getFn hi []

theorem reward (ha : PR u (fun x => (A x).code)) {a : X → Bool} (hc : PR u a)
    {i : ∀ x, Fin (n x)} (hi : PR u (fun x => (i x).val)) :
    PR u (fun x => (A x).reward (a x) (i x)) :=
  (ha.branch hc).snd.vecEntry hi

theorem enumPop (hd : PR u n) (hN : PR u (fun x => (B x).N)) :
    Enum u (I := fun x => Pop (n x) (B x)) (fun _ => popName) := hd.enumFin.word hN

theorem elem {s : ∀ x, Pop (n x) (B x)} (hs : PR u (fun x => popName (s x)))
    {i : ∀ x, Fin (B x).N} (hi : PR u (fun x => (i x).val)) :
    PR u (fun x => (s x (i x)).val) :=
  PR.getFn (a := fun x j => (s x j).val) hs hi 0

theorem action {a : ∀ x, Move (B x)} (ha : PR u (fun x => moveName (a x)))
    {i : ∀ x, Fin (B x).N} (hi : PR u (fun x => (i x).val)) :
    PR u (fun x => act (a x) (i x)) :=
  PR.getFn (a := fun x => act (a x)) ha hi false

theorem countWord {v : ∀ x, Fin (n x) → Bool} (hn : PR u n)
    (hv : PR u (fun x => List.ofFn (v x))) :
    PR u (fun x => weight (v x)) := by
  unfold weight
  apply hn.enumFin.sumNat
  intro Y V _ a r i hr hi
  have h := (hv.sub r hr).getFn (i := i) hi false
  exact (h.eq (const true)).ite (const 1) (const 0)

theorem enumMove (hN : PR u (fun x => (B x).N)) (hK : PR u (fun x => (B x).K)) :
    Enum u (I := fun x => Move (B x)) (fun _ => moveName) := by
  have h : Enum u (I := fun x => Fin (B x).N → Bool) (fun _ v => List.ofFn v) :=
    (enumBool u).word hN
  have he := h.subtype (p := fun x v => weight v = (B x).K) (by
    intro Y V _ a r v hr hv
    exact ((hN.sub r hr).countWord (v := v) hv).eq (hK.sub r hr))
  exact he.equiv (fun x => moveEquiv (B x))

end PR
end Competing.Alg
