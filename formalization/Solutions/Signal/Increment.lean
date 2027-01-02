module
public import Solutions.Signal.Net

/-! The actual first-summation differences advance by one calibrated bank increment whenever their copies are interior on a full routed history. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Function
open scoped Classical
namespace Competing

open Memory Memory.Node Colony
open Empirical Calibration
namespace Signal
variable {m p n : ℕ} {P : Plan m p} {A : Hardware m p}
variable {v : V (size m p)} {b : Budget} {t : ℕ}

open Calendar Calendar.Logic Calendar.Logic.Gate
variable {I : Type} [Fintype I] {U : Logic.Table I} {j j' : Fin U.circuit.n}
  {g : Gate I} {a d : Bool}
local notation "C" => U.circuit
local notation "M" => U.circuit.n
local notation "F" => Fin U.circuit.n → ℝ

variable {w δ ε : ℚ} {θ : Trim U.circuit.n} {q : ℝ}
  {x e : ℕ → Space U.circuit.n} {l r : ℕ}
local notation "L" => period U.circuit.n
local notation "B" => U.circuit.layout.board w δ
local notation "H" => Board.apparatus B ε θ
local notation "Z" => inputs B ε θ q x
local notation "X" => readings B ε θ q x
local notation "Vₗ" => fun k : ℕ => rows X (k*L)
local notation "Eₗ" => fun k : ℕ => bank B ε θ U.coeff a e k / ((ε:ℝ)*w)

theorem preclip (h : Path B ε θ q x e)
    (hr : Ready B ε θ q x (l*L + L + slot j.succ) j)
    (hj : (C).group j = first a d) :
    ∃ y : F, Z (l*L+L+slot j.succ) j =
      (C).net ((Vₗ) l) y j + (1/2 - (H).β q/w - (C).avg ((Vₗ) l) input) +
      filtered B ε θ e j (l*L+L+slot j.succ) / ((ε:ℝ)*w) := by
  let t := l*L + L + slot j.succ
  have he : (C).group j ≠ (C).inp := by rw [hj];simp [Logic.Table.circuit]
  have hi : (B).ext j = false := by
    change Logic.Table.ext ((C).group j) = _
    rw [hj];rfl
  have hn : (B).input j = false := decide_eq_false he
  refine ⟨takeAt X t j.succ true,?_⟩
  rw [h.direct hr hi hn,Circuit.slot_sum,row_base]
  have hcost : (B).cost j = (C).cost ((C).group j) := rfl
  rw [hcost,Circuit.cancel _ _ _ _ he]
  change _ - (C).avg ((Vₗ) l) input + 1/2 - (H).β q/w +
    _ / ((ε:ℝ)*w) = _
  unfold t;ring

def Live (U : Logic.Table I) (w δ ε : ℚ) (θ : Trim U.circuit.n) (q : ℝ)
    (x : ℕ → Space U.circuit.n) (l : ℕ) (a : Bool) :=
  let B' := U.circuit.layout.board w δ
  ∀ d j, U.circuit.group j = first a d →
    let t := l*period U.circuit.n + slot j.succ
    Ready B' ε θ q x t j ∧ readings B' ε θ q x t j = inputs B' ε θ q x t j

theorem increment (h : Path B ε θ q x e) (hr : Live U w δ ε θ q x (l+1) a) :
    u U a ((Vₗ) (l+1)) = u U a ((Vₗ) l) + (Eₗ) (l+1) := by
  let f := fun j => filtered B ε θ e j ((l+1)*L+stamp j) / ((ε:ℝ)*w)
  have he : (Eₗ) (l+1) = ∑ j, (U.coeff a j:ℝ)*f j := by
    simp only [bank,f,sum_div,mul_div_assoc]
  rw [he]
  apply update (1/2 - (H).β q/w - (C).avg ((Vₗ) l) input)
  intro d j hj
  obtain ⟨h₁,h₂⟩ := hr d j hj
  simp only [rows,f,stamp]
  rw [h₂,Nat.succ_mul]
  rw [Nat.succ_mul] at h₁
  exact preclip h h₁ hj

end Signal
end Competing
