module
public import Solutions.Window.Device

/-! Proposition C.3 (adjacent interchange), deterministic part. The
time is independent of the starting law and of the real quota in
the outer band. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Competing.Memory
namespace Competing.Calendar
variable {n t u a b m j : ℕ} {β τ : ℝ} {B : Board n} {v y : ℕ → ℝ}

theorem Track.extinguish (h : Track B v y a b (1/5) β 0) (f : Stable B 0 τ m)
    (safe : B.Safe) (hj : 1 < (j:ℝ)*((B.δ:ℝ)/10))
    (ht : a + margin n m + j*blockLen n ≤ t) (hb : t ≤ b) :
    v t = 0 := by
  refine h.gone f safe le_rfl hj ht hb ?_
  intro x hx hx' _
  have h0 : a + span n ≤ x := by unfold margin at hx;omega
  refine ⟨(h.delay x h0 (by omega)).trans (by linarith [h.valid.delta.1]),mean_le (by omega) ?_⟩
  intro s hs
  have h1 := hs.near'
  have h2 := hs.lt
  linarith [h.limit (t := s) (by omega) (by omega)]

theorem Track.finish (h : Track B v y a b (1/5) β 0) (f : Stable B 0 τ m)
    (safe : B.Safe) (hj : 1 < (j:ℝ)*((B.δ:ℝ)/10))
    (ht : a + margin n m + j*blockLen n + span n ≤ t) (hb : t ≤ b) :
    v t = 0 ∧ y t ≤ 8 := by
  exact ⟨h.extinguish f safe hj (by omega) hb,
    h.off f (by omega) hb fun u hu hu' => h.extinguish f safe hj (by omega) (by omega)⟩

def finishTime (n m j : ℕ) :=
  memory n + 3 + margin n m + j*blockLen n + 2*span n

namespace Board.Built
variable {ε : ℚ} {θ : Trim n} {q : ℝ} (h : B.Built ε θ)
include h

theorem finish (f : Stable B 0 τ m) (hj : 1 < (j:ℝ)*((B.δ:ℝ)/10)) (w : Values n)
    (hq : |(B.apparatus ε θ).β q| ≤ (B.δ:ℝ)/20) {x : Space n} (hx : simplex x)
    (ht : finishTime n m j ≤ t) :
    (B.swap ε θ w q)^[t] x = (B.apparatus ε θ).π := by
  let A := B.apparatus ε θ
  let p := fun t => (B.swap ε θ w q)^[t] x
  have hl := h.swapped f hx hq w t
  obtain ⟨hp,hs⟩ := h.legal.alt_path hx w q
  have hn := span_eq n
  unfold finishTime at ht
  refine h.legal.silent_lands (x := p) (u := A.vAlt q ∘ p) (q := q) (t := t)
    (by omega) (hp _) (fun s hs' _ => (hs s (by omega)).2.2) ?_
  intro s hs₁ hs₂
  obtain ⟨hz,hy⟩ := hl.finish f h.safe hj (t := s) (by omega) hs₂.le
  refine ⟨hz,hy.trans ?_⟩
  change 8 ≤ (B.width (d0 (2*n)):ℝ)
  rw [B.width₀]
  exact_mod_cast h.valid.enough

theorem lands (f : Stable B 0 τ m) (w : Values n) {T : SetUp n}
    (hq : ∀ q ∈ T.J.closed, 1/2 ≤ q ∧ q ≤ 1/2 + (ε:ℝ)*B.δ/20) :
    ((B.apparatus ε θ).pack w T).swapLands := by
  have hd : 0 < (B.δ:ℝ)/10 := by linarith [h.valid.delta.1]
  obtain ⟨j,hj⟩ := exists_nat_gt (1 / ((B.δ:ℝ)/10))
  refine ⟨finishTime n m j,fun q hq' x hx => ?_⟩
  exact h.finish f ((div_lt_iff₀ hd).mp hj) w (h.quota (hq q hq')) hx le_rfl

end Board.Built
end Competing.Calendar
