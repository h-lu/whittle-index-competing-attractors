module
public import Solutions.Algorithms.Single

/-! Primitive recursive entries of the genuine labelled product kernel,
per-arm reward and priority constraints. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset
open scoped Classical
namespace Competing.Alg
variable {d : ℕ} {b : Budget}

def ordered (x : Pop d b) (a : Move b) :=
  ∀ i j, act a i = true → act a j = false → (x i).val ≤ (x j).val

theorem top_ordered (x : Pop d b) : ordered x (topK Fin.val x) := by
  intro i j hi hj
  apply topK_order Fin.val x i _ j
  · simpa [act] using hj
  · simpa [act] using hi

theorem respects_of_ordered {f : Pop d b → Move b} (h : ∀ x, ordered x (f x)) :
    Support.Respects Fin.val (Support.deterministic f) := by
  intro s x a ha i hi j hj
  have he : a = f x := by simpa [Support.deterministic] using ha
  subst a
  exact h x i j (by simpa [act]) (by simpa [act])

def stepQ (A : RationalArm d) (x : Pop d b) (a : Move b) (y : Pop d b) :=
  ∏ i, A.transition (act a i) (x i) (y i)

def payQ (A : RationalArm d) (x : Pop d b) (a : Move b) :=
  (∑ i, A.reward (act a i) (x i)) / (b.N:ℚ)

@[simp] theorem cast_stepQ (A : RationalArm d) (x : Pop d b) (a : Move b) (y : Pop d b) :
    (stepQ A x a y : ℝ) = A.real.step x a y := by
  simp only [stepQ,Rat.cast_prod,Arm.step,RationalArm.real]

@[simp] theorem cast_payQ (A : RationalArm d) (x : Pop d b) (a : Move b) :
    (payQ A x a : ℝ) = A.real.reward x a := by
  simp only [payQ,Rat.cast_div,Rat.cast_sum,Rat.cast_natCast,Arm.reward,RationalArm.real]

theorem step_pos {A : RationalArm d} (h : A.good) (x : Pop d b) (a : Move b) (y : Pop d b) :
    0 < A.real.step x a y := by
  rw [← cast_stepQ,Rat.cast_pos]
  exact prod_pos fun i _ => h.2.1 ..

theorem chain_positive {A : RationalArm d} (h : A.good) (f : Pop d b → Move b) :
    (Arm.labelledChain h.1 f).Positive :=
  FinChain.positive_one fun x y => step_pos h x (f x) y

namespace PR
variable {X U : Type} [Primcodable U] {u : X → U} {n : X → ℕ}
  {B : X → Budget} {A : ∀ t, RationalArm (n t)} {x y : ∀ t, Pop (n t) (B t)}
  {a : ∀ t, Move (B t)}

theorem step (hA : PR u (fun t => (A t).code)) (hn : PR u (fun t => (B t).N))
    (hx : PR u (fun t => popName (x t))) (ha : PR u (fun t => moveName (a t)))
    (hy : PR u (fun t => popName (y t))) :
    PR u (fun t => stepQ (A t) (x t) (a t) (y t)) := by
  apply hn.enumFin.prodQ
  intro Y V _ v r i hr hi
  exact (hA.sub r hr).transition ((ha.sub r hr).action hi)
    ((hx.sub r hr).elem hi) ((hy.sub r hr).elem hi)

theorem pay (hA : PR u (fun t => (A t).code)) (hn : PR u (fun t => (B t).N))
    (hx : PR u (fun t => popName (x t))) (ha : PR u (fun t => moveName (a t))) :
    PR u (fun t => payQ (A t) (x t) (a t)) := by
  apply PR.div _ hn.rat
  apply hn.enumFin.sumQ
  intro Y V _ v r i hr hi
  exact (hA.sub r hr).reward ((ha.sub r hr).action hi) ((hx.sub r hr).elem hi)

theorem priority (hn : PR u (fun t => (B t).N))
    (hx : PR u (fun t => popName (x t))) (ha : PR u (fun t => moveName (a t))) :
    Test u (fun t => ordered (x t) (a t)) := by
  unfold ordered
  apply hn.enumFin.all
  intro Y V _ v r i hr hi
  apply (hn.sub r hr).enumFin.all
  intro Z W _ w s j hs hj
  have ha' := (ha.sub r hr).sub s hs
  have hx' := (hx.sub r hr).sub s hs
  have hi' := hi.sub s hs
  exact ((ha'.action hi').eq (.const true)).imp
    (((ha'.action hj).eq (.const false)).imp ((hx'.elem hi').nle (hx'.elem hj)))

theorem count (hn : PR u (fun t => (B t).N)) (hx : PR u (fun t => popName (x t)))
    {i : ∀ t, Fin (n t)} (hi : PR u (fun t => (i t).val)) :
    PR u (fun t => counts (x t) (i t)) := by
  have h : PR u (fun t => ∑ k, if (x t k).val = (i t).val then (1 : ℕ) else 0) := by
    apply hn.enumFin.sumNat
    intro Y V _ v r k hr hk
    exact (((hx.sub r hr).elem hk).eq (hi.sub r hr)).ite (.const 1) (.const 0)
  exact h.congr fun t => by simp [counts, Fin.val_inj]

theorem countList (hd : PR u n) (hn : PR u (fun t => (B t).N))
    (hx : PR u (fun t => popName (x t))) : PR u (fun t => List.ofFn (counts (x t))) := by
  apply hd.ofFn
  intro Y V _ v r i hr hi
  exact (hn.sub r hr).count (hx.sub r hr) hi

end PR

structure Population extends Instance where
  b : Budget

namespace Population
def data (p : Population) := (p.A.code,p.b.N,p.b.K)
def mdp (p : Population) (rank : Bool) : Problem (Pop p.d p.b) (Move p.b) where
  row := stepQ p.A
  reward := payQ p.A
  allowed x a := if rank then ordered x a else True

theorem valid (p : Population) (rank : Bool) : (p.mdp rank).Valid := by
  refine ⟨⟨fun _ => ⟨0,p.good.1.1⟩⟩,fun x => ⟨topK Fin.val x,?_⟩,fun i a j => ?_,fun i a => ?_⟩
  · cases rank <;> simp [mdp,top_ordered]
  · simpa only [mdp,cast_stepQ] using step_pos p.good i a j
  · simpa only [mdp,cast_stepQ] using Arm.step_total p.good.1 i a

theorem run (rank : Bool) :
    Runnable data (S := fun p => Pop p.d p.b) (A := fun p => Move p.b)
      (fun _ => popName) (fun _ => moveName) (fun p => p.mdp rank) := by
  have hA : PR data (fun p => p.A.code) := (PR.input data).fst
  have hN : PR data (fun p => p.b.N) := (PR.input data).snd.fst
  have hK : PR data (fun p => p.b.K) := (PR.input data).snd.snd
  refine ⟨fun _ => popName_inj ..,hA.dim.enumPop hN,hN.enumMove hK,?_,?_,?_⟩
  · intro Y V _ v r x a y hr hx ha hy
    exact (hA.sub r hr).step (hN.sub r hr) hx ha hy
  · intro Y V _ v r x a hr hx ha
    exact (hA.sub r hr).pay (hN.sub r hr) hx ha
  · intro Y V _ v r x a hr hx ha
    cases rank
    · exact Test.trivial
    · exact (hN.sub r hr).priority hx ha

theorem machine (rank : Bool) : ∃ c : Program, ∀ p : Population,
    ∃ v h, (p.mdp rank).Cert v h ∧ Prints c p.data (nameQ v) :=
  (run rank).machine fun p => (p.valid rank).complete

end Population
end Competing.Alg
