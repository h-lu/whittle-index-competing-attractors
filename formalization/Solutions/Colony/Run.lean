module
public import Solutions.Colony.Robust

/-! A single array realizes the real process and arbitrary isolated tests.
Column t produces the state at t+1. The artificial input string is used
before date a. The zero and full versions use the same actual capacities. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Function
open scoped Classical
namespace Competing

open Memory Memory.Node
namespace Colony
variable {m p N K L t u : ℕ}

abbrev Rule (m p N : ℕ) := ℕ → Row m p N → Fin N → Bool
abbrev Scroll (m p N : ℕ) := Fin N → ℕ → Draw m p
def active (K : ℕ) : Rule m p N := fun _ x => take K x

def policy (R : ℕ → Prop) (a : ℕ) (init : Bool) (K : ℕ) : Rule m p N :=
  fun t x i => if R t ∧ lane (x i) then (if t < a then init else take K x i)
    else normal (x i)

def advance (P : Plan m p) (z : Fin N → Draw m p) (x : Row m p N) (a : Fin N → Bool) :
    Row m p N := fun i => tick P (z i) (a i) (x i)

def walk (P : Plan m p) (π : Rule m p N) (x : Row m p N) (e : Scroll m p N) :
    ℕ → Row m p N
  | 0 => x
  | t+1 => let y := walk P π x e t
           advance P (fun i => e i t) y (π t y)

@[simp] theorem walk_start (P : Plan m p) (π : Rule m p N) (x : Row m p N) (e : Scroll m p N) :
    walk P π x e 0 = x := rfl

theorem evolve (P : Plan m p) (π : Rule m p N) (x : Row m p N) (e : Scroll m p N)
    (t : ℕ) (i : Fin N) :
    walk P π x e (t+1) i = tick P (e i t) (π t (walk P π x e t) i) (walk P π x e t i) := rfl

def Isolated (P : Plan m p) (R : ℕ → Prop) :=
  0 < P.ρ ∧ ∀ t, R t → ∀ i, ref i = false → ∀ k : Age p, R (t+(k.val+1)) → P.line i k ≤ 0

variable {P : Plan m p} {R : ℕ → Prop} {x y : Row m p N} {s : Finset (Fin N)}
    {a : ℕ} {init : Bool}

theorem Isolated.step (h : Isolated P R) (hc : Compares R t s x y)
    (hk : K+s.card ≤ L) {e f : Fin N → Draw m p} (he : ∀ i ∉ s, e i = f i) :
    Compares R (t+1) s (advance P e x (policy R a init K t x))
      (advance P f y (policy R a init L t y)) := by
  intro i hi
  rw [advance,advance,he i hi]
  apply (hc i hi).move
  intro j hj l hl
  have hy := ((hc i hi).match_ctrl j).mpr hj
  by_cases hb : R t ∧ lane (x i)
  · have ha : R t ∧ lane (y i) := ⟨hb.1,(hc i hi).lane_eq.mp hb.2⟩
    have hr := (lane_ctrl (p := p) j).mp (hj ▸ hb.2)
    rw [policy,policy,ite_eq_left ha,ite_eq_left hb]
    split
    · exact id
    by_cases hu : take K x i = true
    · rw [hc.activations hb.1 hi hb.2 hk hu,hu];exact id
    rw [Bool.eq_false_iff.mpr hu]
    cases take L y i
    · exact id
    simpa only [hr,Bool.not_false] using decreasing P (f i) h.1 (h.2 t hb.1 j hr l hl)
  have ha : ¬(R t ∧ lane (y i)) := fun v => hb ⟨v.1,(hc i hi).lane_eq.mpr v.2⟩
  rw [policy,policy,ite_eq_right ha,ite_eq_right hb,hj,hy]
  exact id

theorem Isolated.compare (h : Isolated P R) (hk : K+s.card ≤ L)
    {e f : Scroll m p N} (he : ∀ i ∉ s, e i = f i) (x : Row m p N) (t) :
    Compares R t s (walk P (policy R a init K) x e t)
      (walk P (policy R a init L) x f t) := by
  induction t with
  | zero => exact fun _ _ => .eq _
  | succ t ih => exact h.step ih hk (fun _ hi => congrFun (he _ hi) t)

end Colony
end Competing
