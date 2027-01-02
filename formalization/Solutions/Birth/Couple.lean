module
public import Solutions.Birth.Fair

/-! A coupling supplies both action laws and constrains every bit of
every supported pair. Even repeated zero changes are literal equality. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset
open scoped Classical
namespace Competing.Memory.Birth
open Mass
variable {p : ℕ}

abbrev Pair (p : ℕ) := Word p × Word p
abbrev Joint (p : ℕ) := Mass (Pair p)
abbrev Field (p : ℕ) := Age p → ℚ

def follows (d : Field p) (a : Pair p) :=
  ∀ k, a.1 k ≠ a.2 k → d k ≠ 0 ∧ allowed (d k) (a.1 k)

structure Valid (u : Joint p) (b d : Field p) : Prop where
  law : prob u
  support : on u (follows d)
  start : ∀ k, push u Prod.fst (readBit k) = b k
  finish : ∀ k, push u Prod.snd (readBit k) = b k + d k

def fair (p : ℕ) : Field p := fun _ => 1/2

def outcome (u : Joint p) (r a : Bool) :=
  if a = r then push u Prod.fst else push u Prod.snd

namespace Valid
variable {u : Joint p} {b d : Field p} (h : Valid u b d)
include h

theorem probability (r a : Bool) : prob (outcome u r a) := by
  unfold outcome
  split <;> exact push_prob h.law _

theorem same (hz : ∀ k, d k = 0) : push u Prod.fst = push u Prod.snd := by
  apply LinearMap.ext
  intro f
  rw [push_apply,push_apply,← basis,← basis u (f ∘ Prod.snd)]
  refine sum_congr rfl fun a _ => ?_
  rcases (plus_coeff h.law.1 a).eq_or_lt with he|he
  · rw [← he,zero_mul,zero_mul]
  have ha : a.1 = a.2 := funext fun k => by_contra fun hk => (h.support a he k hk).1 (hz k)
  simp [ha]

theorem zero (hz : ∀ k, d k = 0) (r : Bool) : outcome u r true = outcome u r false := by
  simp only [outcome,h.same hz,ite_self]

theorem change (r : Bool) (k) :
    outcome u r (!r) (readBit k) - outcome u r r (readBit k) = d k := by
  cases r <;> simp only [outcome,↓reduceIte,Bool.not_true,Bool.not_false,Bool.true_eq_false,
    Bool.false_eq_true,h.start,h.finish,add_sub_cancel_left]

end Valid

def coupled (f : Word p → Mass (Word p)) : Joint p :=
  bind (flat (Word p)) (fun x => push (f x) (Prod.mk x))

theorem coupled_fst {f : Word p → Mass (Word p)} (hf : ∀ x, prob (f x)) :
    push (coupled f) Prod.fst = flat (Word p) := push_first hf

theorem coupled_snd (f : Word p → Mass (Word p)) (g : Word p → ℚ) :
    push (coupled f) Prod.snd g = flat (Word p) (fun x => f x g) := rfl

theorem coupled_valid {f : Word p → Mass (Word p)} {d : Field p} (hf : ∀ x, prob (f x))
    (hs : ∀ x, on (f x) (fun y => follows d (x,y)))
    (hm : ∀ k, flat (Word p) (fun x => f x (readBit k)) = 1/2 + d k) :
    Valid (coupled f) (fair p) d := by
  have hp (x) := push_prob (hf x) (Prod.mk x)
  refine ⟨bind_prob (flat_prob _) hp,bind_on (fun x => ?_) hp,fun k => ?_,hm⟩
  · exact push_on (hs x) (hf x) fun y hy => hy
  rw [coupled_fst hf,bit_mean];rfl

variable {I : Type} [Fintype I]

def common (f : I → Field p) (i : I) (z : Fin (bins (Function.uncurry f))) : Word p :=
  fun k => hit (f i k) z

def two (f : I → Field p) (i j : I) : Joint p :=
  push (flat (Fin (bins (Function.uncurry f)))) fun z => (common f i z,common f j z)

theorem common_valid {f : I → Field p} (hf : ∀ i k, f i k ∈ Set.Icc (0:ℚ) 1)
    (i j : I) {d : Field p} (hd : ∀ k, f j k = f i k + d k) : Valid (two f i j) (f i) d := by
  have hp := uniform_prob (bins_pos (Function.uncurry f))
  refine ⟨push_prob hp _,push_all hp ?_,fun k => mean (Function.uncurry f) (i,k) (hf i k),
    fun k => (mean (Function.uncurry f) (j,k) (hf j k)).trans (hd k)⟩
  intro z k hk
  change hit (f i k) z ≠ hit (f j k) z at hk
  refine ⟨fun he => hk (by rw [hd,he,add_zero]),?_⟩
  unfold allowed
  change hit (f i k) z = decide (d k < 0)
  by_cases h : d k < 0
  · rw [decide_eq_true h]
    cases hi : hit (f i k) z
    · have hj : hit (f j k) z = true := by
        cases hj : hit (f j k) z
        · exact (hk (hi.trans hj.symm)).elim
        rfl
      exact (Bool.false_ne_true (hi.symm.trans (hit_mono (by linarith [hd k] : f j k ≤ f i k) z hj))).elim
    rfl
  rw [decide_eq_false h]
  cases hi : hit (f i k) z
  · rfl
  exact (hk (hi.trans (hit_mono (by linarith [hd k] : f i k ≤ f j k) z hi).symm)).elim

theorem common_complement {f : I → Field p} (hf : ∀ i k, f i k ∈ Set.Icc (0:ℚ) 1)
    (i j : I) (k) (h : f i k + f j k = 1) (z : Fin (bins (Function.uncurry f))) :
    common f j z.rev k = !(common f i z k) :=
  hit_reflect (aligned (hf i k) (bins_dvd (Function.uncurry f) (i,k))) h z

end Competing.Memory.Birth
