module
public import Solutions.Machine.Fast

/-! Bounded loops may call a nested computation. Retain the
original input and supply the current iteration index to the body. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Function
namespace Competing.Calendar.Machine

variable {I J : Type} {p : Scale I} {a b : I → ℕ}
variable {X Y Z W : Type} [Reg X] [Reg Y] [Reg Z] [Reg W]
variable {x : I → X} {y : I → Y} {z : I → Z}

structure Cycle (a : I → ℕ) where
  arg : I
  k : ℕ
  bound : k < a arg

def Scale.during (p : Scale I) (a : I → ℕ) := p.pull (Cycle.arg (a := a))
def entry (x : I → X) (r : I → ℕ → Y) (u : Cycle a) := (x u.arg,u.k,r u.arg u.k)

theorem Small.outer (ha : Small p a) {b : I → ℕ} :
    Small (p.during b) (fun u => a u.arg) := ha.pull Cycle.arg

theorem Small.index (ha : Small p a) : Small (p.during a) Cycle.k :=
  ha.outer.mono (fun u => u.bound.le)

namespace Fast
theorem iterate {r : I → ℕ → Y} (ha : Fast p x a) (hs : Small p a)
    (h₀ : Fast p x (fun i => r i 0))
    (h : Fast (p.during a) (fun u => r u.arg u.k) (fun u => r u.arg (u.k+1))) :
    Fast p x (fun i => r i (a i)) := by
  obtain ⟨D,k,hk⟩ := h
  refine (h₀.pair ha).thenRun (pack (D := D.loop) (hs.mul (p.power k).inc) ?_)
  exact fun i => Device.runs (r i) fun j hj => hk ⟨i,j,hj⟩

theorem repeatSteps (r : I → ℕ → Y) (ha : Fast p x a) (hs : Small p a)
    (h₀ : Fast p x (fun i => r i 0))
    (h : Fast (p.during a) (entry x r) (fun u => r u.arg (u.k+1))) :
    Fast p x (fun i => r i (a i)) := by
  let z := fun i k => (x i,k,r i k)
  exact (iterate (r := z) ha hs ((id p x).pair ((nat 0).pair h₀))
    (fst.pair (snd.left.inc.pair h))).right.right

theorem outer {r : I → ℕ → Z} {b : I → ℕ} (hy : Fast p x y) :
    Fast (p.during b) (entry x r) (fun u => y u.arg) :=
  fst.thenRun (hy.pull Cycle.arg)

theorem index {r : I → ℕ → Z} : Fast (p.during a) (entry x r) Cycle.k :=
  snd.left

theorem previous {r : I → ℕ → Z} : Fast (p.during a) (entry x r) (fun u => r u.arg u.k) :=
  snd.right

theorem add (ha : Fast p x a) (hb : Fast p x b) (hs : Small p b) :
    Fast p x (fun i => a i+b i) := by
  refine repeatSteps (fun i k => a i+k) hb hs ha ?_
  exact previous.inc

theorem sub (ha : Fast p x a) (hb : Fast p x b) (hs : Small p b) :
    Fast p x (fun i => a i-b i) := by
  refine repeatSteps (fun i k => a i-k) hb hs ha ?_
  exact previous.dec.congr (fun u => by rw [Nat.sub_sub])

theorem mul (ha : Fast p x a) (hb : Fast p x b) (hu : Small p a) (hs : Small p b) :
    Fast p x (fun i => a i*b i) := by
  refine repeatSteps (fun i k => a i*k) hb hs (by simp;exact nat _) ?_
  simp only [Nat.mul_succ]
  exact previous.add ha.outer hu.outer

end Fast
end Competing.Calendar.Machine
