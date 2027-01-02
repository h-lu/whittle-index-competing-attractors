module
public import Solutions.Chance.Transpose

/-! Independent draws indexed by dates. All tests on a horizon n use
only indices strictly below n. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Function
open scoped Classical
namespace Competing
namespace Chance
variable {X Y Z I J : Type}

variable (μ : Chance X) {n a b : ℕ}

def series (n : ℕ) (x : X) := over (fun _ => μ) (range n) (fun _ => x)

def past (n : ℕ) (f : (ℕ → X) → Y) : Prop :=
  ∀ ⦃u v⦄, (∀ i, i < n → u i = v i) → f u = f v

theorem past.uses {f : (ℕ → X) → Y} (hf : past n f) : Uses (range n) f :=
  fun _ _ h => hf fun _ hi => h _ (mem_range.mpr hi)
theorem past.mono {f : (ℕ → X) → Y} (hf : past n f) (h : n ≤ b) : past b f :=
  fun _ _ hh => hf fun _ hi => hh _ (hi.trans_le h)
theorem past.comp {f : (ℕ → X) → Y} (hf : past n f) (g : Y → Z) :
    past n (fun u => g (f u)) := fun _ _ h => congrArg _ (hf h)

variable (x : X)
theorem truncate {f : (ℕ → X) → ℝ} (hf : past a f) (h : a ≤ n) :
    (μ.series n x).E f = (μ.series a x).E f :=
  localize _ _ _ (range_mono h) hf.uses

theorem step (n : ℕ) (f : (ℕ → X) → ℝ) :
    (μ.series (n+1) x).E f = (μ.series n x).E fun y => μ.E fun z => f (update y n z) := by
  rw [series,range_add_one,sample _ _ notMem_range_self,swap];rfl

theorem prepend (n : ℕ) (f : (ℕ → X) → ℝ) :
    (μ.series (n+1) x).E f = μ.E fun z => (μ.series n x).E fun y => f (Nat.casesOn · z y) := by
  induction n generalizing f with
  | zero =>
    rw [step,series,range_zero,empty,E_pure]
    apply congr
    intro z
    apply congrArg f;ext i;cases i <;> simp
  | succ n ih =>
    rw [step,ih]
    refine congr _ fun z => ?_
    rw [step]
    refine congr _ fun y => congr _ fun w => congrArg f ?_
    funext i
    cases i with
    | zero => simp
    | succ i => by_cases h : i = n <;> simp [h]

def shift (a : ℕ) (y : ℕ → X) := fun i => y (a+i)

theorem later (a b : ℕ) (f : (ℕ → X) → ℝ) :
    (μ.series (a+b) x).E (fun y => f (shift a y)) = (μ.series b x).E f := by
  induction a with
  | zero => rw [Nat.zero_add];unfold shift;simp only [Nat.zero_add]
  | succ a ih =>
    rw [Nat.succ_add,prepend,← ih,← μ.const ((μ.series _ x).E _)]
    apply congr
    intro z
    refine congr _ fun y => congrArg f ?_
    funext i;rw [shift,shift,Nat.succ_add]

theorem depends {f : (ℕ → X) → Y} (hf : past b f) (a) :
    Uses (Ico a (a+b)) (fun y => f (shift a y)) :=
  fun _ _ h => hf fun i hi => h _ (mem_Ico.mpr ⟨by omega,by omega⟩)

theorem window {f : (ℕ → X) → ℝ} (hf : past b f) (h : a+b ≤ n) :
    (μ.series n x).E (fun y => f (shift a y)) = (μ.series b x).E f := by
  rw [truncate μ x (f := fun y => f (shift a y)) (a := a+b) (fun u v hu => hf fun i hi => hu _ (Nat.add_lt_add_left hi a)) h,later]

end Chance
end Competing
