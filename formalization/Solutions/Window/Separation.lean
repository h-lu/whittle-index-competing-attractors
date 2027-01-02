module
public import Solutions.Window.Track

/-! Two large samples in one finite window must lie in a single
opposite pair. Each ancestor on the inhibited side would have to
overcome a large ancestor on the other side. This proof gives
finite bounds without extraction of a limiting history. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
namespace Competing.Calendar
variable {n a b s t u r H m : ℕ} {c β κ τ : ℝ} {B : Board n} {v y : ℕ → ℝ}

def burn (n m : ℕ) := 2*span n + (m+1)*blockLen n

structure Fine (B : Board n) (κ τ : ℝ) (m H : ℕ) : Prop where
  positive : 0 < τ
  length : 1 < (m:ℝ) * (τ / 4000)
  small : B.error κ ≤ τ/4000
  total : B.error κ * ((H + burn n m : ℕ):ℝ) < τ/2

namespace Track
variable (h : Track B v y a b c β κ) (f : Fine B κ τ m H)
include h f

theorem large_parent (ha : a + span n ≤ s) (hs : s ≤ u)
    (hb : u ≤ b) (hg : u ≤ s + (H + burn n m)) (hu : τ ≤ v u) :
    ∃ r, r ≤ s ∧ s ≤ r + blockLen n ∧ r ≡ u [MOD period n] ∧ τ/2 < v r := by
  have he : B.error κ * ((u-s:ℕ):ℝ) < τ/2 :=
    (mul_le_mul_of_nonneg_left (by exact_mod_cast (show u-s ≤ H+burn n m by omega))
      h.nonneg.le).trans_lt f.total
  obtain ⟨r,h1,h2,h3,h4⟩ := ancestor hs h.nonneg.le (by linarith [f.positive] :
    B.error κ * ((u-s:ℕ):ℝ) < v u)
    (n := n) (fun x hx hl _ => h.parent (by omega) (by omega))
  exact ⟨r,h1,h2,h3,by linarith⟩

theorem defeat (ha : a + span n + 1 ≤ s) (hs : s ≤ u)
    (hb : u ≤ b) (hg : u + 1 ≤ s + (H + burn n m)) (hu : τ ≤ v u)
    (hd : strong n s u) (hv : 0 < v s) :
    ∃ r, Parent n s r ∧ v s + τ/4000 ≤ v r := by
  obtain ⟨r,h1,h2,h3,h4⟩ := h.large_parent f (s := s-1) (by omega)
    (by omega) hb (by omega) hu
  have he := h.valid.strong_loss (by omega : span n ≤ s)
    (h.history (by omega) (hs.trans hb))
    (show s - span n ≤ r by rw [twice]; have := block_pos n;omega) (by omega)
    (hd.of_mod Nat.ModEq.rfl h3)
  obtain ⟨z,hz,hz'⟩ := mean_max (by omega : span n ≤ s) v
  exact ⟨z,hz,by linarith [f.small,h.upper (by omega) (hs.trans hb) hv]⟩

theorem separated_left (ha : a + burn n m ≤ r)
    (hrt : r ≤ t) (hru : r ≤ u) (ht : t ≤ r+H) (hu : u ≤ r+H)
    (hb : t ≤ b) (hb' : u ≤ b) (h1 : τ ≤ v t) (h2 : τ ≤ v u)
    (hd : strong n t u) : False := by
  have hburn : burn n m = 2*span n + (m * blockLen n + blockLen n) := by
    rw [burn,add_mul,one_mul]
  obtain ⟨z,hz,hz',hz'',hv⟩ := h.large_parent f (s := r) (by omega) hrt hb (by omega) h1
  let start := r - (m * blockLen n + blockLen n)
  have hl : a + 2*span n ≤ start := by unfold start;omega
  have hs : start + m * blockLen n ≤ z := by unfold start;omega
  have hp := span_pos n
  have h0 : v z ≤ 0 :=
    extinct (n := n) (by linarith [f.positive]) f.length hs
      (fun s h3 h4 => (h.levels s (by omega) (by omega)).2)
      (fun s h3 h4 he => h.defeat f (by omega) (by omega) hb' (by unfold start at h3;omega)
        h2 (hd.of_mod (he.trans hz'') Nat.ModEq.rfl))
  linarith [f.positive]

theorem paired (ha : a + burn n m ≤ t) (ha' : a + burn n m ≤ u)
    (ht : t ≤ u+H) (hu : u ≤ t+H) (hb : t ≤ b) (hb' : u ≤ b)
    (h1 : τ ≤ v t) (h2 : τ ≤ v u) : t ≡ u [MOD half n] := by
  by_contra he
  rcases orientation he with hd|hd
  · exact h.separated_left f (r := min t u) (by omega) (min_le_left ..)
      (min_le_right ..) (by omega) (by omega) hb hb' h1 h2 hd
  exact h.separated_left f (r := min t u) (by omega) (min_le_right ..)
    (min_le_left ..) (by omega) (by omega) hb' hb h2 h1 hd

theorem isolated (ha : a + burn n m + span n ≤ t)
    (hb : t ≤ b) (hh : span n ≤ H) (ht : τ ≤ v t) :
    B.loss v t ≤ span n * τ := by
  refine h.valid.pair_loss (by omega) (h.history (by omega) hb) f.positive.le ?_
  intro k hk
  have hv := back_bounds t k (by omega)
  exact le_of_not_ge fun h' => hk (h.paired f (by omega) (by omega)
    (by omega) (by omega) hb (by omega) ht h')

end Track
end Competing.Calendar
