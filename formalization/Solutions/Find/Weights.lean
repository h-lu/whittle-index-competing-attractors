module
public import Solutions.Find.Finite

/-! Evaluate finite laws by their actual signed masses. The number
of uniform threshold bins depends on the candidate probabilities. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset
open scoped Classical
namespace Competing
open Alg
variable {X U : Type} [Primcodable U] {u : X → U}
namespace Memory
open Birth Mass
variable {J I : Type} {p m : ℕ} {a : X → ℚ} {ε : X → ℚ} {S : Table m p}
  {θ : X → Ctrl m → Tilt p}


def PM (u : X → U) (v : X → Mass J) := ∀ j, PR u (fun x => coeff (v x) j)

namespace PM
variable {v : X → Mass J}

theorem const (a : Mass J) : PM u (fun _ => a) := fun _ => PR.const _

theorem eval [Fintype J] (h : PM u v) {f : X → J → ℚ}
    (hf : ∀ j, PR u (fun x => f x j)) : PR u (fun x => v x (f x)) := by
  simp only [← basis]
  exact PR.fsum _ fun i => (h i).mul (hf i)

theorem push [Fintype J] (h : PM u v) (g : J → I) : PM u (fun x => Mass.push (v x) g) :=
  fun i => h.eval (f := fun _ => flag i ∘ g) (fun _ => PR.const _)

theorem bind [Fintype J] (h : PM u v) {g : X → J → Mass I}
    (hg : ∀ j, PM u (fun x => g x j)) :
    PM u (fun x => Mass.bind (v x) (g x)) :=
  fun i => h.eval (f := fun x j => g x j (flag i)) (fun j => hg j i)

theorem uniform {n : X → ℕ} {f : ∀ x, Fin (n x) → J} (hn : PR u n)
    (hf : ∀ j, CheckOver u (I := fun x => Fin (n x)) (fun _ => Fin.val)
      (fun x i => j = f x i)) : PM u (fun x => Mass.push (flat (Fin (n x))) (f x)) := by
  intro j
  simp only [coeff,push_apply,flat,weights_apply,Fintype.card_fin,Function.comp_apply,flag]
  apply hn.enumFin.sumQ
  intro Y W _ v s i hs hi
  exact ((PR.const 1).div (hn.sub s hs).rat).mul
    ((hf j s i hs hi).ite (PR.const 1) (PR.const 0))

end PM
namespace Birth

variable {n : X → ℕ} {k : ∀ x, Fin (n x)} {d : X → Field p}

theorem bin_count [Fintype I] {f : X → I → ℚ} (h : ∀ i, PR u (fun x => f x i)) :
    PR u (fun x => bins (f x)) := PR.nprod _ fun i => (h i).map den

theorem bit (hn : PR u n) (ha : PR u a) (hk : PR u (fun x => (k x).val)) :
    PR u (fun x => hit (a x) (k x)) := (hk.rat.lt (hn.rat.mul ha)).bool

theorem allow (ha : PR u a) (b : Bool) : Test u (fun x => allowed (a x) b) :=
  (PR.const b).eq (ha.lt (.const 0)).bool

theorem wordEq {w : X → Word p} (h : ∀ i, PR u (fun x => w x i)) (y : Word p) :
    Test u (fun x => y = w x) :=
  (Test.finite (f := fun x i => y i = w x i) fun i => (PR.const _).eq (h i)).congr
    (fun _ => funext_iff.symm)

theorem bulk (hd : ∀ k, PR u (fun x => d x k)) (w : Word p) :
    PM u (fun x => many (d x) w) := by
  have hr (j) : PR u (fun x => rate (d x) j) := (PR.const 2).mul (hd j).qabs
  have hn := bin_count (f := fun x => rate (d x)) hr
  refine PM.uniform hn (f := fun x => switched (d x) w) ?_
  intro y Y W _ v s i hs hi
  apply wordEq
  intro j
  exact (((allow (hd j) (w j)).sub s hs).and
    ((bit (hn.sub s hs) ((hr j).sub s hs) hi).eq (PR.const true))).ite
      (PR.const _) (PR.const _)

theorem threshold [Fintype I] {f : X → I → Field p}
    (h : ∀ i j, PR u (fun x => f x i j)) (i j) :
    PM u (fun x => two (f x) i j) := by
  have hn := bin_count (f := fun x => Function.uncurry (f x)) (fun p => h p.1 p.2)
  refine PM.uniform hn (f := fun x z => (common (f x) i z, common (f x) j z)) ?_
  intro y Y W _ v s k hs hk
  have he (i) (a : Word p) : Test v (fun x => a = common (f (s x)) i (k x)) :=
    wordEq (fun l => bit (hn.sub s hs) ((h i l).sub s hs) hk) a
  exact ((he i y.1).and (he j y.2)).congr fun _ => by simp only [Prod.ext_iff]

theorem individual {t : X → Tilt p} (hd : ∀ k, PR u (fun x => d x k))
    (ht : ∀ k l, PR u (fun x => t x k l)) (w : Word p) :
    PM u (fun x => single (d x) (t x) w) := by
  have he (k) : PR u (fun x => weight (d x) (t x) w k) :=
    ((allow (hd k) (w k)).ite (PR.const 1) (PR.const 0)).mul
      (((PR.const 2).mul (hd k).qabs).add
        (PR.fsum _ fun l => (ht k l).mul (PR.const (spin l w))))
  intro y
  simp only [coeff,single_eval]
  exact (PR.const _).add (PR.fsum _ fun i => (he i).mul (PR.const _))

end Birth
end Memory
end Competing
