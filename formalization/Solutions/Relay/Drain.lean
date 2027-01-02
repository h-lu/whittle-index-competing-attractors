module
public import Solutions.Relay.Sample

/-! Finite extinction for a sampled decrease, applied both to the marker level and its deficit from one. -/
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

def Decrease (f : ℕ → ℝ) (a b : ℕ) (d x : ℝ) :=
  hist f a (· ≤ x) ∧ ∀ t, a ≤ t → t ≤ b → ∀ c, c ≤ x → hist f t (· ≤ c) →
    0 < f t → f t + d ≤ c

variable {f : ℕ → ℝ} {d x : ℝ}
namespace Decrease
variable (h : Decrease f a b d x) (hd : 0 < d) (hx : 0 ≤ x)
include h hd hx

theorem keep (ht : a ≤ t) (hu : t ≤ b) : f t ≤ x := by
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    by_contra! hh
    have he := h.2 t ht hu x le_rfl (by
      intro j hj hk
      by_cases hm : a ≤ j
      · exact ih j hj hm (by omega)
      exact h.1 j (by omega) (by omega)) (hx.trans_lt hh)
    linarith

theorem bound (ht : a+1000*k ≤ t) (hu : t ≤ b) (hv : 0 < f t) : f t + k*d ≤ x := by
  induction k generalizing t with
  | zero => simpa using h.keep hd hx (by omega) hu
  | succ k ih =>
    have hh : hist f t (· ≤ max 0 (x-k*d)) := by
      intro j hj hk
      rcases le_or_gt (f j) 0 with hm|hm
      · exact le_max_of_le_left hm
      exact le_max_of_le_right (by linarith [ih (t := j) (by omega) (by omega) hm])
    have he := h.2 t (by omega) hu _ (max_le hx
      (sub_le_self _ (mul_nonneg (Nat.cast_nonneg _) hd.le))) hh hv
    rw [le_max_iff] at he
    push_cast;rcases he with he|he <;> linarith

theorem hit (ht : a+1000*k ≤ t) (hu : t ≤ b) (hk : x ≤ k*d) : f t ≤ 0 := by
  by_contra! hh
  linarith [h.bound hd hx ht hu hh]

end Decrease

def limit (δ : ℚ) := ⌈1/((δ:ℝ)/10)⌉₊
def wait (δ : ℚ) := 1000*limit δ

theorem enough (h : 0 < (δ:ℝ)) : 1 ≤ (limit δ:ℝ)*((δ:ℝ)/10) :=
  (div_le_iff₀ (by positivity)).mp (Nat.le_ceil _)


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

local notation "A" => fun j : ℕ => rows G (j*L)
local notation "Zₗ" => fun j : ℕ => pre U w δ y (j*L)
local notation "ℳ" => fun j : ℕ => Signal.activity y (j*L)
local notation "Δ" => fun j : ℕ => disturbance U w δ β y (j*L)

namespace Course
variable (h : Course U w δ β y T)
include h

theorem ascent (ha : 4000 ≤ a) (hb : b*L ≤ T)
    (hx : hist (ℳ) a (3/5 ≤ ·))
    (hf : ∀ k, a ≤ k → k ≤ b → (A) (k-1) (C).output = 0) :
    Decrease (fun j => 1-(ℳ) j) a b (D/10) (4/10) := by
  refine ⟨fun j hj hk => by linarith [hx j hj hk],?_⟩
  intro t ht hu c hc hh hv
  have hm : hist (ℳ) t (1-c ≤ ·) := fun j hj hk => by linarith [hh j hj hk]
  have he := h.ascend (by omega) ((Nat.mul_le_mul_right _ hu).trans hb) (hf t ht hu)
    (by linarith : 3/5 ≤ 1-c) hm
  change 0 < 1-min 1 (max (-y (t*L)) 0) at hv
  change 1-min 1 (max (-y (t*L)) 0) + D/10 ≤ c
  rcases le_total 1 (max (-y (t*L)) 0) with hl|hl
  · rw [min_eq_left hl] at hv;linarith
  rw [min_eq_right hl]
  linarith [le_max_left (-y (t*L)) 0]

theorem falling (ha : 4000 ≤ a) (hb : b*L ≤ T)
    (hf : ∀ k, a ≤ k → k ≤ b → (A) (k-1) (C).output = 1) :
    Decrease (ℳ) a b (D/10) 1 := by
  refine ⟨fun _ _ _ => (activity_unit ..).2,?_⟩
  intro t ht hu c hc hh hv
  have he := h.fall (by omega) ((Nat.mul_le_mul_right _ hu).trans hb) (hf t ht hu) hc hh
  exact (add_le_add_left (activated hv le_rfl) _).trans he

theorem fading (ha : 4000 ≤ a) (hb : b*L ≤ T) (hx : hist (ℳ) a (· ≤ 4/10)) :
    Decrease (ℳ) a b (D/10) (4/10) := by
  refine ⟨hx,?_⟩
  intro t ht hu c hc hh hv
  have he := h.retreat (by omega) ((Nat.mul_le_mul_right _ hu).trans hb) hc hh
  exact (add_le_add_left (activated hv le_rfl) _).trans he

end Course

end Relay
end Calendar
end Competing
