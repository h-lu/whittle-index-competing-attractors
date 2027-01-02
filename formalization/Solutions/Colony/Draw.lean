module
public import Solutions.Colony.Cohort
public import Solutions.Birth.Physical

/-! Per-label potential transitions. The reservoir coin is a separate factor.
Pairs outside the required support are sent to equal words, so all
pointwise couplings hold even on null arrays. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Function
open scoped Classical
namespace Competing

open Memory Memory.Node
namespace Colony
variable {m p N K L t u : ℕ}

open Birth
structure Back (m p : ℕ) where
  dest : Option (Node m p)
  pairs : Ctrl m → Pair p
  extra : Word p
  deriving Fintype

abbrev Draw (m p : ℕ) := Back m p × Bool
def blank (m p : ℕ) : Draw m p :=
  (⟨none,fun _ => (fun _ => false,fun _ => false),fun _ => false⟩,false)

def sanitize (d : Field p) (z : Pair p) :=
  if Birth.follows d z then z else (z.1,z.1)

theorem supported (d : Field p) (z : Pair p) : Birth.follows d (sanitize d z) := by
  unfold sanitize
  split
  · assumption
  exact fun _ h => (h rfl).elim

def choose (r a : Bool) (z : Pair p) := if a = r then z.1 else z.2

variable (P : Plan m p) (e : Draw m p)
def issue (i : Ctrl m) (a : Bool) :=
  choose (ref i) a (sanitize (P.move i) (e.1.pairs i))

def fresh (a : Bool) : Node m p → Node m p
  | ctrl i => slot (P.device.family i a) (issue P e i a) 0
  | slot u w k => if h : k.val < p then slot u w ⟨k.val+1,by omega⟩ else pool e.2
  | spare => slot true e.1.extra 0
  | pool _ => pool e.2

def tick (a : Bool) (z : Node m p) := e.1.dest.getD (fresh P e a z)

theorem destination (a : Bool) (z : Node m p) (i) :
    tick P e a z = ctrl i ↔ e.1.dest = some (ctrl i) := by
  unfold tick
  cases h : e.1.dest <;> simp only [Option.getD,Option.some.injEq,reduceCtorEq]
  cases z <;> simp [fresh];split <;> simp

theorem changes (i : Ctrl m) (k : Age p)
    (h : issue P e i (ref i) k ≠ issue P e i (!ref i) k) :
    P.line i k / P.ρ^(k.val+1) ≠ 0 ∧
    issue P e i (ref i) k = decide (P.line i k / P.ρ^(k.val+1) < 0) := by
  simp only [issue,choose,Bool.not_eq_self,↓reduceIte] at h ⊢
  exact supported (P.move i) (e.1.pairs i) k h

theorem decreasing {i : Ctrl m} {k : Age p} (hs : 0 < P.ρ) (h : P.line i k ≤ 0)
    (hy : issue P e i (!ref i) k = true) : issue P e i (ref i) k = true := by
  by_contra hx
  obtain ⟨hn,he⟩ := changes P e i k (hy ▸ hx)
  exact hx (he.trans (decide_eq_true
    (lt_of_le_of_ne (div_nonpos_of_nonpos_of_nonneg h (pow_pos hs _).le) hn)))

theorem increasing {i : Ctrl m} {k : Age p} (hs : 0 < P.ρ) (h : 0 ≤ P.line i k)
    (hy : issue P e i (ref i) k = true) : issue P e i (!ref i) k = true := by
  by_contra hx
  obtain ⟨_,he⟩ := changes P e i k (fun he => hx (he.symm.trans hy))
  exact (not_lt.mpr (div_nonneg h (pow_pos hs _).le)) (of_decide_eq_true (he.symm.trans hy))

theorem same {i : Ctrl m} {k : Age p} (h : P.line i k = 0) (a b : Bool) :
    issue P e i a k = issue P e i b k := by
  have he : issue P e i (ref i) k = issue P e i (!ref i) k :=
    by_contra fun hn => (changes P e i k hn).1 (by rw [h,zero_div])
  cases hr : ref i <;> cases a <;> cases b <;> simp [hr] at he ⊢ <;> solve | exact he | exact he.symm

end Colony
end Competing
