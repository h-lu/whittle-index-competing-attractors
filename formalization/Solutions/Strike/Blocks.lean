module
public import Solutions.Strike.Calm

/-! Each trial clears the finite residual memory and one input period, then raises the clock in the last period. The follow-up event is observed through a prescribed finite date. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Function
open scoped Classical
namespace Competing

open Memory Memory.Node Colony
open Empirical
namespace Innovation
variable {m p N K t u : ℕ} {P : Plan m p}

variable {b : Budget} {η : ℝ}

variable {Ω : Type} {T : ℕ} {μ : Chance Ω} {h : P.Admissible} {X : Ω → ℕ → Row m p b.N}



open Real Chance
variable {a s i j k l r n L H : ℕ} {c B D A ε : ℝ} {v : ℕ → ℝ} {d : Ω → Prop}
local notation "e₀" => error P b
local notation "X₀" => fun z => error P b (X z)
local notation "M₀" => (size m p:ℝ)
local notation "J" => jump m p

local notation "runs" => streak (m := m) (p := p) b
local notation "ball" => hits (m := m) (p := p) b
local notation "calms" => calm (m := m) (p := p) b

namespace Trials

def base (a i : ℕ) := a+2002*i
def target (a i : ℕ) := base a i + 2001
def shift (a i L : ℕ) (D : ℝ) (t : ℕ) := if target a i * L ≤ t then D else 0

def block (b : Budget) (e : ℕ → V (size m p)) (a L : ℕ) (D B : ℝ) (i : ℕ) :=
  streak (m := m) (p := p) b e (base a i * L) (2002*L) (shift a i L D) B

def missed (b : Budget) (e : ℕ → V (size m p)) (a L : ℕ) (D B : ℝ) (n : ℕ) :=
  ∀ i, i < n → ¬block (m := m) (p := p) b e a L D B i

def success (b : Budget) (e : ℕ → V (size m p)) (a L : ℕ) (D B : ℝ) (n k : ℕ) :=
  ∃ i, i < n ∧ block (m := m) (p := p) b e a L D B i ∧
    calm (m := m) (p := p) b e (base a (i+1)*L) L (k-base a (i+1)) B

local notation "ready" => block (m := m) (p := p) b
local notation "empty₀" => missed (m := m) (p := p) b
local notation "good" => success (m := m) (p := p) b

theorem base_next (a i) : base a (i+1) = target a i + 1 := by unfold target base;omega

theorem base_add (a i L) : base a i * L + 2002*L = base a (i+1)*L := by
  rw [← add_mul,show base a i + 2002 = base a (i+1) by unfold base;omega]

theorem base_mono (a) : Monotone (base a) := by intro i j hij;unfold base;omega

theorem shift_bound (hd : 0 < D) (a i L j : ℕ) : |shift a i L D j| ≤ D := by
  unfold shift;split <;> simp [hd.le,abs_of_pos hd]

theorem known_block : Known X (base a (i+1)*L)
    (fun z => ready ((X₀) z) a L D B i) := by
  rw [← base_add]
  exact observed_streak

theorem known_miss : Known X (base a n*L)
    (fun z => empty₀ ((X₀) z) a L D B n) := by
  intro z w he
  apply propext
  have hh (i) (hi : i < n) : ready ((X₀) z) a L D B i = ready ((X₀) w) a L D B i :=
    known_block.later (Nat.mul_le_mul_right _ (base_mono a (show i+1 ≤ n from hi))) z w he
  constructor <;> intro hf i hi
  · rw [← hh i hi];exact hf i hi
  rw [hh i hi];exact hf i hi

theorem known_success (ht : base a n ≤ k) :
    Known X (k*L) (fun z => good ((X₀) z) a L D B n k) := by
  have pair (i) (hi : i < n) :
      Known X (k*L) (fun z => ready ((X₀) z) a L D B i ∧
        calms ((X₀) z) (base a (i+1)*L) L (k-base a (i+1)) B) := by
    have hh := (base_mono a (show i+1 ≤ n from hi)).trans ht
    have he : base a (i+1)*L + (k-base a (i+1))*L = k*L := by
      rw [← add_mul,Nat.add_sub_of_le hh]
    intro z w hz
    exact congrArg₂ And (known_block.later (Nat.mul_le_mul_right _ hh) z w hz)
      (observed_calm.later he.le z w hz)
  intro z w he
  apply propext
  constructor <;> rintro ⟨i,hi,hf⟩ <;> refine ⟨i,hi,?_⟩
  · exact (pair i hi z w he).mp hf
  exact (pair i hi z w he).mpr hf

end Trials

end Innovation
end Competing
