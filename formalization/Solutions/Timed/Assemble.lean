module
public import Solutions.Timed.Horizon
public import Solutions.Timed.Payload

/-! Sum the interval bounds over every stage that can matter.
Each stage has just one initial preparation interval. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Filter Topology
namespace Competing.Calendar.Machine.Timed
variable {w : ℕ → ℝ} {i j k l a b c m n d r s t K B : ℕ} {p q ε E F : ℝ}

def Presented (w : ℕ → ℝ) (p : ℝ) (d s : ℕ) :=
  ∀ j < repetitions s, ((period s*d:ℕ):ℝ)*p ≤
    mass w (beginWord s j*d) (beginWord s (j+1)*d)

theorem Presented.blocks (h : Presented w p d s) :
    Blocks w p ((onset s+Timer.overhead s)*d) (period s*d) (repetitions s) := by
  intro j hj
  simpa only [beginWord,add_mul,mul_assoc] using h j hj

theorem Presented.stage (h : Presented w p d s) (hs : 0 < s) (hw : ∀ t, 0 ≤ w t)
    (hp : p ≤ 1) (he : 0 ≤ E)
    (hu : onset s*d ≤ n → ((Timer.overhead s*d:ℕ):ℝ) ≤ E)
    (ht : ((period s*d:ℕ):ℝ) ≤ E) :
    Covers w p (3*E) n (onset s*d) (onset (s+1)*d) := by
  by_cases h₀ : onset s*d ≤ n
  · have hv := empty_cover (a := onset s*d) (m := Timer.overhead s*d)
      (b := (onset s+Timer.overhead s)*d) (n := n) hw hp (by rw [add_mul])
    rw [onset_succ hs,duration,← add_assoc,add_mul _ (repetitions s * period s),mul_assoc]
    exact (hv.join (h.blocks.covers hw hp n)).weaken (by linarith [hu h₀])
  exact ⟨by positivity,fun i j hi hj _ hn => by omega⟩

theorem cover_many (h : Covers w p E n 0 (onset t*d))
    (g : ∀ s, t ≤ s → s < t+k → Covers w p F n (onset s*d) (onset (s+1)*d)) :
    Covers w p (E+k*F) n 0 (onset (t+k)*d) := by
  induction k with
  | zero => simpa
  | succ k ih =>
    have ht := (ih (fun s hs hg => g s hs (by omega))).join (g (t+k) (by omega) (by omega))
    rw [← add_assoc]
    exact ht.weaken (by push_cast;linarith)

theorem late_cover (B : ℕ) (hd : 0 < d) (hε : 0 < ε) :
    ∀ᶠ r in atTop, ∀ n, ScaleWindow B r n → ∀ (w : ℕ → ℝ) (p : ℝ),
      (∀ t, 0 ≤ w t) → p ≤ 1 → (∀ s, r-4 ≤ s → s ≤ r+1 → Presented w p d s) →
        Covers w p (19*ε*n) n 0 n := by
  obtain ⟨A,ha⟩ := large_choose hε
  filter_upwards [eventual_back (early_small A d B),period_small A d B,
    eventual_window (buffer_small A d),eventually_ge_atTop (B+5)]
    with r h₁ h₂ h₃ hr
  intro n hn w p hw hp hg
  have hl : ((onset (r-4)*d:ℕ):ℝ) ≤ ε*n :=
    real_small ha hε.le (h₁ n (by rw [show r-4+4 = r by omega];exact hn))
  have he := (empty_cover (n := n) (a := 0) (b := onset (r-4)*d)
    (m := onset (r-4)*d) hw hp (by omega)).weaken hl
  have hh := cover_many (k := 6) (F := 3*(ε*n)) he (fun s hs ht =>
    (hg s hs (by omega)).stage (by omega) hw hp (by positivity)
      (fun h => real_small ha hε.le (h₃ s hs n h))
      (real_small ha hε.le (h₂ n hn s (by omega))))
  rw [show r-4+6 = r+2 by omega] at hh
  refine ⟨by positivity,fun i j hi hj hj' hn' => ?_⟩
  exact (hh.weaken (F := 19*ε*n) (by norm_num;linarith)).lower i j hi hj
    (hj'.trans (hn.last (by omega) hd)) hn'

end Competing.Calendar.Machine.Timed
