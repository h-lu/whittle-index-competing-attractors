module
public import Solutions.Calendar.Wires

/-! Physical controller order. A flat immediately precedes each
responsive controller. D₀ absorbs the bottom remainder. The finite
difference of successive distances to the bottom gives each width. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Competing.Memory
namespace Competing.Calendar
variable {n : ℕ}

abbrev Pos (n : ℕ) := Ctrl (2*n)
def gate (j : Fin n) : Pos n := ⟨2*j.val+1,by omega⟩
def flat (j : Fin n) : Pos n := ⟨2*j.val,by omega⟩

theorem gate_lt (j : Fin n) : gate j < d0 (2*n) := by
  simp only [gate,d0,Fin.lt_def];omega

theorem flat_lt (j : Fin n) : flat j < gate j := Nat.lt_succ_self _

theorem gate_inj (n) : Function.Injective (gate (n := n)) := by
  intro i j h
  simp only [gate,Fin.ext_iff] at *
  omega

theorem flat_inj (n) : Function.Injective (flat (n := n)) := by
  intro i j h
  simp only [flat,Fin.ext_iff] at *
  omega

theorem before_ne (i j : Fin n) : flat i ≠ gate j := by
  simp only [flat,gate,ne_eq,Fin.ext_iff];omega

theorem block {i : Pos n} (hi : i ≤ d0 (2*n)) :
    i = d0 (2*n) ∨ (∃ j, i = flat j) ∨ ∃ j, i = gate j := by
  rcases hi.eq_or_lt with he|hl
  · exact Or.inl he
  change i.val < 2*n at hl
  let j : Fin n := ⟨i.val/2,by omega⟩
  right
  by_cases he : i.val % 2 = 0
  · exact Or.inl ⟨j,Fin.ext (by simp only [flat,j]; omega)⟩
  exact Or.inr ⟨j,Fin.ext (by simp only [gate,j];omega)⟩

theorem gate_sum {M : Type*} [AddCommMonoid M] (f : Pos n → M)
    (hb : f (d0 (2*n)) = 0) (hf : ∀ j, f (flat j) = 0) :
    ∑ i ∈ Iic (d0 (2*n)), f i = ∑ j, f (gate j) := by
  have hs : univ.image (gate (n := n)) ⊆ Iic (d0 (2*n)) := by
    intro i h
    obtain ⟨j,_,rfl⟩ := mem_image.mp h
    exact mem_Iic.mpr (gate_lt j).le
  rw [← sum_subset hs, sum_image (gate_inj n).injOn]
  intro i hi he
  rcases block (mem_Iic.mp hi) with rfl|⟨j,rfl⟩|⟨j,rfl⟩
  · exact hb
  · exact hf j
  exact (he (mem_image_of_mem _ (mem_univ _))).elim

structure Board (n : ℕ) extends Schedule n where
  W : Network n
  input : Fin n → Bool
  cost : Fin n → ℚ

namespace Board
variable (B : Board n)

def start (j : Fin n) :=
  B.δ + B.level j + B.lam * ((if B.input j then 0 else B.cost j) - 1/2)

def height : Label n → ℚ := Fin.cases 12 B.start

def border (k : ℕ) :=
  if k%2 = 0 then
    if h : k/2 < n+1 then B.height ⟨k/2,h⟩ else 0
  else if h : k/2 < n then B.start ⟨k/2,h⟩ + B.lam else 0

def width (i : Pos n) :=
  if i ≤ d0 (2*n) then B.border i.val - B.border (i.val+1)
  else if i = c1 (2*n) then 1/5 else 4/5

theorem even (j : Label n) : B.border (2*j.val) = B.height j := by
  rw [border,ite_eq_left (by omega),dite_eq_left (by omega)]
  exact congrArg _ (Fin.ext (by simp))

theorem odd (j : Fin n) : B.border (2*j.val+1) = B.start j + B.lam := by
  rw [border,ite_eq_right (by omega),dite_eq_left (by omega)]
  exact congrArg (· + B.lam) (congrArg B.start (Fin.ext (by simp;omega)))

theorem next (j : Fin n) : B.border (2*j.val+1+1) = B.start j := by
  rw [show 2*j.val+1+1 = 2*j.succ.val by simp; ring,B.even,height,Fin.cases_succ]

theorem bottom : B.border (2*n+1) = 0 := by
  rw [border,ite_eq_right (by omega),dite_eq_right (by omega)]

theorem width₀ : B.width (d0 (2*n)) = B.height (Fin.last n) := by
  rw [width,ite_eq_left le_rfl]
  change B.border (2*n) - B.border (2*n+1) = _
  rw [B.bottom,sub_zero]
  exact B.even (Fin.last n)

theorem width₁ : B.width (c1 (2*n)) = 1/5 := by simp [width,c1,d0,Fin.le_def]
theorem width₂ : B.width (c2 (2*n)) = 4/5 := by simp [width,c1,c2,d0,Fin.le_def,Fin.ext_iff]

theorem width_flat (j) :
    B.width (flat j) = B.height j.castSucc - (B.start j + B.lam) := by
  rw [width,ite_eq_left ((flat_lt j).trans (gate_lt j)).le]
  exact congrArg₂ (· - ·) (B.even j.castSucc) (B.odd j)

theorem width_gate (j) : B.width (gate j) = B.lam := by
  rw [width,ite_eq_left (gate_lt j).le]
  change B.border (2*j.val+1) - B.border (2*j.val+1+1) = _
  rw [B.odd,B.next,add_sub_cancel_left]

theorem telescope (k : ℕ) (hk : k ≤ 2*n+1) (s : Finset (Pos n))
    (hs : ∀ i, i ∈ s ↔ k ≤ i.val ∧ i.val ≤ 2*n) :
    ∑ i ∈ s, B.width i = B.border k := by
  have ht := sum_Ico_sub (fun i => -B.border i) hk
  rw [B.bottom,neg_zero,zero_sub,neg_neg] at ht
  refine (sum_bij (fun i _ => i.val) ?_ (fun _ _ _ _ he => Fin.ext he) ?_ ?_).trans ht
  · intro i hi
    rw [mem_Ico]
    have := (hs i).mp hi;omega
  · intro i hi
    rw [mem_Ico] at hi
    exact ⟨⟨i,by omega⟩,(hs _).mpr (by simp; omega),rfl⟩
  intro i hi
  rw [width,ite_eq_left (show i ≤ d0 (2*n) from ((hs i).mp hi).2)]
  ring

theorem total : ∑ i, B.width i = 13 := by
  have h : B.border 0 = 12 := by
    have := B.even 0
    simpa [height] using this
  rw [sum_blocks,B.width₁,B.width₂,B.telescope 0 (by omega) _ (by simp [d0,Fin.le_def]),h]
  norm_num

theorem tail_gate (j) : tail (fun i => (B.width i:ℝ)) (gate j) = B.start j := by
  rw [tail,← Rat.cast_sum,B.telescope (2*j.val+1+1) (by omega),B.next]
  intro i
  rw [mem_Ioc]
  exact Iff.rfl

end Board
end Competing.Calendar
