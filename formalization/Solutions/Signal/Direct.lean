module
public import Solutions.Signal.Full

/-! On one full marker history only the aligned active lags remain. Route the observed passive readings without a per-period approximation. -/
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

open Calendar Mass
variable {B : Board n} {ε : ℚ} {θ : Trim n} {w : Bool → Fin n → ℚ} {a : Bool}
local notation "nn" => 2*n
local notation "L" => period n
local notation "H" => B.apparatus ε θ
local notation "Q" => B.table.make ε θ
local notation "D" => Node (2*n) (memory n)
local notation "Vn" => V (size (2*n) (memory n))

variable {e : ℕ → V (size (2*n) (memory n))} {l T : ℕ} {η : ℝ}

variable {x : ℕ → Space n} {q : ℝ} {i : Fin n} {k : Step n}
local notation "Y" => Hardware.y H q ∘ x
local notation "s₀" => Hardware.measured H ∘ x
local notation "Z" => inputs B ε θ q x
local notation "X" => readings B ε θ q x

theorem aligned (ht : Calendar.span n ≤ t) (hm : t % L = slot i.succ)
    (k : Step n) :
    back t k % L = 0 ↔ Calendar.residue k = slot i.succ := by
  have he : reaches n t 0 (slot i.succ) := by
    unfold reaches Nat.ModEq
    rw [hm,zero_add,Nat.mod_eq_of_lt (period_lt _)]
  constructor
  · exact fun h => he.res (period_lt _) ht (by simpa [Nat.ModEq] using h)
  intro hk
  have hh := reached (k := k) ht
  rw [hk] at hh
  have hl : back t k ≡ 0 [MOD L] := Nat.ModEq.rfl.add_right_cancel (Nat.ModEq.symm hh |>.trans he)
  simpa [Nat.ModEq] using hl

theorem direct_sum (ht : Calendar.span n ≤ t) (hm : t % L = slot i.succ)
    (hi : B.ext i = false) :
    (∑ k, B.φ k (flagDay n (back t k))) = (B.level i:ℝ) := by
  have he (k : Step n) :
      B.φ k (flagDay n (back t k)) =
        if Calendar.residue k = slot i.succ then (B.level i:ℝ)/2000 else 0 := by
    simp only [flagDay,aligned ht hm]
    split
    next hk =>
      have hg : g₁ 1 = 1 := read_one (by norm_num)
      rw [B.c_direct hk,hg,hi]
      simp
    norm_num [Board.φ,clip]
  simp only [he,← sum_filter,sum_const,nsmul_eq_mul,
    residue_count n (slot i.succ) (period_lt _) (slot_pos i)]
  push_cast;ring

def Ready (B : Board n) (ε : ℚ) (θ : Trim n) (q : ℝ) (x : ℕ → Space n) (t : ℕ) (i : Fin n) :=
  Calendar.span n < t ∧ t % period n = slot i.succ ∧
    (∀ k : Step n, Full (B.apparatus ε θ) q x (back t k)) ∧
    Sources i.succ (readings B ε θ q x) t

theorem Path.direct (h : Path B ε θ q x e) (hr : Ready B ε θ q x t i)
    (hi : B.ext i = false) (hn : B.input i = false) :
    Z t i = B.received X t i.succ - (B.cost i:ℝ) + 1/2 - (H).β q / B.lam +
      filtered B ε θ e i t / ((ε:ℝ)*B.lam) := by
  obtain ⟨ht,hm,hf,hs⟩ := hr
  rw [h.input ht hf,direct_sum ht.le hm hi,h.built.valid.receive hs,Board.start,hn,
    ite_eq_right (by decide)]
  push_cast
  field_simp [h.built.valid.lam.ne']
  ring

end Signal
end Competing
