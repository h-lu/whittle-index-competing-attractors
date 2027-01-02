module
public import Solutions.Copies.Signals

/-! Exact summation over the two possible incoming lag types when
all responsive readings occur on slots. No assumption that just one
controller is responsive at a source date is used. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset
namespace Competing.Calendar
variable {n t u m j a b : ℕ} {W : Network n} {B : Board n} {x : ℕ → Fin n → ℝ}
  {z : Label n} {k : Step n} {i : Fin n} {v y : ℕ → ℝ} {c κ τ β : ℝ}

def Routed (z : Label n) (k : Step n) :=
  ∃ i : Fin n, slot i.succ + ticks k ≡ slot z [MOD half n]

def Sources (z : Label n) (x : ℕ → Fin n → ℝ) (t : ℕ) :=
  ∀ k : Step n, ∀ i, x (back t k) i ≠ 0 → Routed z k

def Slots (z : Label n) (y : ℕ → ℝ) (t : ℕ) :=
  ∀ k : Step n, 81/10 ≤ y (back t k) → Routed z k

def Active (z : Label n) (v : ℕ → ℝ) (t : ℕ) :=
  ∀ k : Step n, v (back t k) ≠ 0 → residue k ≡ slot z [MOD half n]

theorem Routed.coefficients (r : Routed z k) (h : W.Valid) (i : Fin n) :
    W.slope i k = ∑ d : Bool, if Calendar.wire i (z,d) = k then W i (z,d) else 0 := by
  obtain ⟨l,hl⟩ := r
  by_cases hi : i.succ = z
  · have hz : W.slope i k = 0 := by
      by_contra hn
      obtain ⟨he,d,hk,hv⟩ := deliver h hn hl
      subst l
      exact hn (hv.trans (h.noLoop i (z,d) hi))
    simp [hz,h.noLoop i (z,_) hi]
  by_cases hn : W.slope i k = 0
  · rw [hn];symm
    refine sum_eq_zero fun d _ => ?_
    split
    next hd => exact (Network.value W (u := (z,d)) hi).symm.trans (hd.symm ▸ hn)
    rfl
  obtain ⟨he,d,hk,hv⟩ := deliver h hn hl
  subst l
  rw [sum_eq_single d,ite_eq_left hk.symm,hv]
  · intro e _ hd
    exact ite_eq_right fun h' => hd (congrArg Prod.snd
      (wire_unique (u := (z,e)) hi (h'.trans hk)).2)
  simp

namespace Board
variable (B : Board n)

def received (x : ℕ → Fin n → ℝ) (t : ℕ) (z : Label n) :=
  ∑ i, ∑ d, (B.W i (z,d):ℝ)*x (back t (wire i (z,d))) i

def emitted (x : ℕ → Fin n → ℝ) (t : ℕ) :=
  ∑ k : Step n, ∑ i, x (back t k) i * (B.W.slope i k:ℝ)

def gates (y : ℕ → ℝ) (t : ℕ) (i) := B.z i (y t)

theorem passive_eq (y t) : B.passive y t = B.lam * B.emitted (B.gates y) t := by
  simp only [passive,ψ,emitted,mul_sum,gates,mul_assoc]

variable {B}
theorem Valid.receive (h : B.Valid) (hs : Sources z x t) :
    B.emitted x t = B.received x t z := by
  have he (k : Step n) (i) :
      x (back t k) i * (B.W.slope i k:ℝ) =
      ∑ d : Bool, if Calendar.wire i (z,d) = k then
        (B.W i (z,d):ℝ)*x (back t k) i else 0 := by
    by_cases hv : x (back t k) i = 0
    · simp [hv]
    rw [(hs k i hv).coefficients h.wire i,Rat.cast_sum,mul_sum]
    refine sum_congr rfl fun d _ => ?_
    split <;> simp [mul_comm]
  simp only [emitted,received,he]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  simp

theorem Valid.route (h : B.Valid) (safe : B.Safe) (hs : Slots z y t) :
    B.passive y t = B.lam * B.received (B.gates y) t z := by
  rw [B.passive_eq,h.receive]
  intro k i hx
  refine hs k (le_of_not_gt fun hl => hx ?_)
  exact read_zero (div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr (hl.le.trans (bottom_bound h safe i))) h.lam.le)

end Board

namespace Track
variable (h : Track B v y a b c β κ) (f : Stable B κ τ m)
  (safe : B.Safe) (g : Narrow B κ j)
include h f safe g

theorem routed_pair (ht : a + after n m j + 2*span n ≤ t) (hb : t ≤ b)
    (hu : u ≤ b) (hn : u ≤ t + 2*span n) (hn' : t ≤ u + 2*span n)
    (hv : 2/100 ≤ v u) (he : t ≡ u + slot z [MOD half n]) :
    Active z v t ∧ Slots z y t := by
  constructor
  · intro k hk
    have h1 := back_bounds t k (by omega)
    have ha : back t k ≡ u [MOD half n] := of_not_not fun hd =>
      hk (h.silence f safe g (by omega) (by omega) hu (by omega) (by omega) hv hd)
    exact ha.add_left_cancel ((reached (k := k) (by omega : span n ≤ t)).reduce.symm.trans he)
  intro k hk
  have h1 := back_bounds t k (by omega)
  obtain ⟨l,i,hl,hv'⟩ := h.high f (by unfold after margin at ht;omega) (by omega) hk
  have h2 := back_bounds (back t k) l (by omega)
  have hr := reached (k := l) (by omega : span n ≤ back t k)
  rw [hl] at hr
  have ha : back (back t k) l ≡ u [MOD half n] := of_not_not fun hd =>
    (show 0 < v (back (back t k) l) by linarith).ne'
      (h.silence f safe g (by omega) (by omega) hu (by omega) (by omega) hv hd)
  exact ⟨i,ha.add_left_cancel ((shrink (anchored (by omega) hr)).symm.trans he)⟩

end Track
end Competing.Calendar
