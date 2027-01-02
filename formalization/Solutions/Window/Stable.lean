module
public import Solutions.Window.Averaging

/-! Uniform finite contraction estimates. The numerical choices are
conservative and depend on the number of physical gates only. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
namespace Competing.Calendar
variable {n a b t s k m : ℕ} {v y : ℕ → ℝ} {d κ τ c β : ℝ} {B : Board n}

def sweep (n : ℕ) := 200000000000 * blockLen n
def window (n : ℕ) := sweep n + 400*span n
def settle (n m : ℕ) := burn n m + window n

theorem Approx.contract (he : Approx n v a b d)
    (hd : 0 ≤ d) (hs : 2*((blockLen n:ℝ)+1)*d ≤ 1/200000000000)
    (hv : ∀ r, a ≤ r → r ≤ b → v r ∈ Set.Icc (0:ℝ) 1)
    (ha : span n ≤ a) (hb : a + blockLen n + k*blockLen n ≤ b) :
    ∃ l z, Box n v b l z ∧ z-l ≤ max (1/100000000 : ℝ) (1-(k:ℝ)/200000000000) := by
  induction k generalizing b with
  | zero =>
    refine ⟨0,1,fun r hr hh _ => hv _ (by simp at hb;omega) hr,by norm_num⟩
  | succ k ih =>
    rw [Nat.succ_mul] at hb
    have h0 := earlier_phase (by omega : blockLen n ≤ b)
    obtain ⟨l,z,hh,hl⟩ := ih (he.previous (Nat.sub_le ..) h0)
      (fun r h1 h2 => hv _ h1 (by omega)) (by omega)
    obtain ⟨l',z',h',h₂⟩ := hh.contract (he.drop (by omega)) (by omega) hd h0 (by omega)
    rw [Nat.sub_add_cancel (by omega : blockLen n ≤ b)] at h'
    refine ⟨l',z',h',?_⟩
    push_cast
    rcases le_max_iff.mp hl with h|h
    · exact le_max_of_le_left (by linarith)
    by_cases hg : z-l ≤ 1/100000000
    · exact le_max_of_le_left (by linarith)
    exact le_max_of_le_right (by linarith)

theorem Approx.stable (he : Approx n v a b d)
    (hd : 0 ≤ d) (hs : 2*((blockLen n:ℝ)+1)*d ≤ 1/200000000000)
    (hv : ∀ r, a ≤ r → r ≤ b → v r ∈ Set.Icc (0:ℝ) 1)
    (ha : span n ≤ a) (hb : a + blockLen n + sweep n ≤ t)
    (ht : t ≤ b) (hp : t ≡ b [MOD period n]) (hu : ((b-t:ℕ):ℝ)*d ≤ 1/100000000) :
    |v t - v b| ≤ 1/50000000 := by
  obtain ⟨l,z,hh,hl⟩ := (he.previous ht hp).contract (k := 200000000000)
    hd hs (fun r h1 h2 => hv _ h1 (h2.trans ht)) ha hb
  norm_num at hl
  have hr := hh.extend (he.drop (by omega)) (by omega) hd hp
    (by have := block_pos n;omega : t < b+blockLen n) le_rfl hp.symm
  rw [abs_sub_le_iff]
  constructor <;> linarith [hh.self.1,hh.self.2,hr.1,hr.2]

def Board.tol (B : Board n) (κ τ : ℝ) := B.error κ + span n * τ

structure Stable (B : Board n) (κ τ : ℝ) (m : ℕ) : Prop where
  fine : Fine B κ τ m (window n)
  tiny : ((window n:ℝ)+1) * B.tol κ τ ≤ 1/1000000000000

theorem window_le (n) : 400*span n ≤ window n := Nat.le_add_left ..

namespace Track
variable (h : Track B v y a b c β κ) (f : Stable B κ τ m)
include h f

theorem small : B.tol κ τ ≤ 1/1000000000000 ∧ 0 < B.tol κ τ := by
  have hp : 0 < B.tol κ τ := add_pos_of_pos_of_nonneg h.nonneg
    (mul_nonneg (by positivity) f.fine.positive.le)
  exact ⟨(le_mul_of_one_le_left hp.le (by simp)).trans f.tiny,hp⟩

theorem error_small : B.error κ ≤ 1/1000000000000 :=
  (le_add_of_nonneg_right (mul_nonneg (by positivity : (0:ℝ) ≤ span n) f.fine.positive.le)).trans
    (h.small f).1

theorem threshold : τ ≤ 1/1000000000000 :=
  (le_mul_of_one_le_left f.fine.positive.le (by exact_mod_cast span_pos n : (1:ℝ) ≤ span n)).trans
    ((le_add_of_nonneg_left h.nonneg.le).trans (h.small f).1)

theorem side {r : ℕ} (ha : a + burn n m + span n ≤ s)
    (hr : a + burn n m ≤ r) (hs : s ≤ b) (hb : r ≤ b)
    (ht : r + span n ≤ s + window n) (hu : s ≤ r + window n)
    (hh : τ ≤ v r) (hp : s ≡ r [MOD half n]) :
    B.loss v s ≤ span n * τ := by
  refine h.valid.pair_loss (by omega) (h.history (by omega) hs) f.fine.positive.le ?_
  intro k hk
  have hv := back_bounds s k (by omega)
  exact le_of_not_ge fun h' => hk (hp.trans (h.paired f.fine hr (by omega)
    (by omega) (by omega) hb (by omega) hh h'))

theorem stable_forward {r : ℕ} (hr : a + settle n m ≤ r) (hs : r ≤ b) (hv : τ ≤ v r)
    (ht : r ≤ t + 120*span n) (hu : t ≤ r + 120*span n)
    (ha : t ≤ s) (hb : s ≤ b) (hz : s ≤ r + 120*span n)
    (hw : s ≡ r [MOD half n]) (hp : t ≡ s [MOD period n]) :
    |v t - v s| ≤ 1/50000000 := by
  have h0 : window n = sweep n + 400*span n := rfl
  have h1 : settle n m = burn n m + window n := rfl
  have h2 := twice n
  let i := r - (sweep n + 150*span n)
  have hi : a + burn n m + span n ≤ i := by unfold i;omega
  have he : Approx n v i s (B.tol κ τ) := by
    intro x hx hl hm
    have hd := h.side f (s := x) (r := r) (by omega) (by omega) (by omega) hs
      (by unfold i at hx;omega) (by omega) hv ((shrink hm).trans hw)
    exact (h.close_mean (by omega) (hl.trans hb)).trans (add_le_add le_rfl hd)
  have hd := (h.small f).2.le
  have hh : 2*((blockLen n:ℝ)+1)*B.tol κ τ ≤ 1/200000000000 := by
    have hm : 2*((blockLen n:ℝ)+1) ≤ (window n:ℝ)+1 := by
      exact_mod_cast (show 2*(blockLen n+1) ≤ window n+1 by have := block_pos n;omega)
    linarith [f.tiny,mul_le_mul_of_nonneg_right hm hd]
  refine he.stable hd hh (fun x hx hy => h.levels x (by omega) (by omega))
    (by omega) (by unfold i;omega) ha hp ?_
  have hm : ((s-t:ℕ):ℝ) ≤ (window n:ℝ)+1 := by exact_mod_cast
    (show s-t ≤ window n+1 by omega)
  linarith [f.tiny,mul_le_mul_of_nonneg_right hm hd]

end Track
end Competing.Calendar
