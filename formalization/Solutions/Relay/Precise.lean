module
public import Solutions.Relay.Step

/-! A single hot marker gives the compensated update exactly, up to the normalized residuals of this row and the preceding input row. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Function
open scoped Classical
namespace Competing

open Memory Function
namespace Calendar
open Logic Logic.Gate
namespace Relay
variable {I : Type} [Fintype I] {U : Logic.Table I} {n s t k l r u a b j T : ℕ}
  {w δ : ℚ} {β η : ℝ} {y : ℕ → ℝ} {i : Fin U.circuit.n}
  {g : Gate I}

local notation "C" => U.circuit
local notation "nn" => U.circuit.n
local notation "B" => U.circuit.layout.board w δ
local notation "L" => period nn
local notation "H" => half nn
local notation "S" => span nn
local notation "D" => (δ:ℝ)
local notation "v" => Signal.activity y
local notation "G" => Board.gates B y
local notation "O" => rows G

local notation "F" => Fin U.circuit.n → ℝ
local notation "Z" => fun t i => Board.raw B i (y (t+slot i.succ))
variable {p q z : Fin U.circuit.n → ℝ}

def disturbance (U : Logic.Table I) (w δ : ℚ) (β : ℝ) (y : ℕ → ℝ) (t : ℕ) (i : Fin U.circuit.n) :=
  (U.circuit.layout.board w δ).residual β (Signal.activity y) y (t+slot i.succ) / w

theorem mod_period (n k : ℕ) : k*period n ≡ 0 [MOD period n] := by simp [Nat.ModEq]

theorem mod_pair (n k : ℕ) : k*period n ≡ 0 [MOD half n] := shrink (mod_period n k)

theorem length_of (hk : 4000 ≤ k) : 2*span n ≤ k*period n := by
  rw [span,← mul_assoc]
  exact Nat.mul_le_mul_right _ hk


local notation "A" => fun j : ℕ => rows G (j*L)
local notation "Zₗ" => fun j : ℕ => pre U w δ y (j*L)
local notation "ℳ" => fun j : ℕ => Signal.activity y (j*L)
local notation "Δ" => fun j : ℕ => disturbance U w δ β y (j*L)

namespace Course
variable (h : Course U w δ β y T) (hs : Single U.circuit.n y T)
include h hs

omit h in
theorem exact_shift (hk : 4000 ≤ k) (hb : k*L+H ≤ T) (hv : Hot nn y (k*L)) (i : Fin nn) :
    (B).shift i v (k*L+slot i.succ) ((B).residual β v y (k*L+slot i.succ)) = (Δ) k i := by
  have ht : S ≤ k*L := le_trans (by omega) (length_of hk)
  rw [Board.shift,hv.heat_one ht,hs.faint_zero ht hb (mod_period _ _),
    sub_self,mul_zero,mul_zero,add_zero,zero_add]
  rfl

theorem input_pre (hk : 4000 ≤ k) (hb : k*L+H ≤ T) (hv : Hot nn y (k*L))
    (hi : (C).group i = input) :
    (Zₗ) k i = 1/2 - β/w + (Δ) k i := by
  obtain ⟨ha,hr⟩ := h.direct (length_of hk) hb (mod_pair _ _) i
  have hh := U.valid.input_eq h.win.valid h.win.safe hi (by rfl) ha hr β
  dsimp only at hh
  rw [exact_shift hs hk hb hv] at hh
  exact hh

theorem next_pre (hk : 4000 ≤ k) (hb : (k+1)*L+H ≤ T) (hv : Hot nn y ((k+1)*L))
    (hi : internal ((C).group i)) :
    (Zₗ) (k+1) i = (C).net ((A) k) 0 i + (Δ) (k+1) i +
      (1/2 - β/w - (C).avg ((A) k) input) := by
  have hh : 2*S ≤ k*L := length_of hk
  have ht : S+H ≤ k*L := by unfold span period at *;omega
  have hm : k*L-H ≡ H [MOD L] := Nat.ModEq.rfl.add_right_cancel (c := H)
    (by rw [Nat.sub_add_cancel (by omega),← two_mul];simp [Nat.ModEq,period])
  have hz := h.cold hs (by omega : S ≤ k*L-H) (by rw [Nat.succ_mul] at hb;omega) hm
  have he := h.slot_eq (length_of (by omega : 4000 ≤ k+1)) hb (mod_pair _ _) hi.1
  rw [exact_shift hs (by omega) hb hv,noExt hi,
    show (k+1)*L-L = k*L by rw [Nat.succ_mul,Nat.add_sub_cancel],hz] at he
  simp only [pre,he]
  ring

omit hs in
theorem input_mem : (1/2 - β/w) ∈ Set.Icc (0:ℝ) 1 := by
  have hl : |β/(w:ℝ)| ≤ 1/100 := by
    rw [abs_div,abs_of_pos h.width,div_le_iff₀ h.width]
    linarith [h.win.width]
  exact ⟨by linarith [(abs_le.mp hl).2],by linarith [(abs_le.mp hl).1]⟩

theorem average_input (hk : 4000 ≤ k) (hb : k*L+H ≤ T) (hv : Hot nn y (k*L))
    (hd : ∀ i, (C).group i = input → |(Δ) k i| ≤ η) :
    |(C).avg ((A) k) input - (1/2-β/w)| ≤ η :=
  Circuit.tracking («C» := U.circuit) h.input_mem fun i hi =>
    ⟨_,hd i hi,congrArg Calendar.read (h.input_pre hs hk hb hv hi)⟩

theorem accurate (hk : 4000 ≤ k) (hb : (k+1)*L+H ≤ T)
    (hu : Hot nn y (k*L)) (hv : Hot nn y ((k+1)*L))
    (hd : ∀ i, |(Δ) k i| ≤ η) (hd' : ∀ i, |(Δ) (k+1) i| ≤ η) :
    step U ((A) k) 0 ((Zₗ) (k+1)) (2*η) := by
  have ha := h.average_input hs hk (by rw [Nat.succ_mul] at hb;omega) hu (fun i _ => hd i)
  intro i hi
  have hw := h.next_pre hs hk hb hv hi
  dsimp only at hw ha hd' ⊢
  rw [hw,abs_le]
  constructor <;> linarith only [(abs_le.mp ha).1,(abs_le.mp ha).2,(abs_le.mp (hd' i)).1,(abs_le.mp (hd' i)).2]

end Course

end Relay
end Calendar
end Competing
