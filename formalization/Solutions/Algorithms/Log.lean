module
public import Solutions.Passage.Search

/-! Rational lower sums for negative logarithms of probabilities.
Adjacent tangent bounds telescope. There is no floating-point operation. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Real Finset Filter Topology
namespace Competing.Alg

def width (p : ℝ) (m : ℕ) := (1-p)/m
def knot (p : ℝ) (m i : ℕ) := p + i*width p m

def negApprox (p : ℝ) (m : ℕ) :=
  ∑ i : Fin m, width p m / knot p m (i.val+1)

theorem negApprox_bounds {p : ℝ} {m : ℕ} (hp : 0 < p) (hp' : p ≤ 1) (hm : 0 < m) :
    negApprox p m ≤ -log p ∧ -log p ≤ negApprox p m + 1/(m*p) := by
  let w := width p m
  let a := knot p m
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  have hw : 0 ≤ w := div_nonneg (sub_nonneg.mpr hp') hm'.le
  have ha (i) : 0 < a i := add_pos_of_pos_of_nonneg hp (mul_nonneg (by positivity) hw)
  have he (i) : a (i+1) = a i+w := by unfold a knot; push_cast; ring
  have h₀ : a 0 = p := by simp [a,knot]
  have h₁ : a m = 1 := by
    unfold a knot width
    rw [mul_div_cancel₀ _ hm'.ne']; ring
  have hl (i) : w/a (i+1) ≤ log (a (i+1)) - log (a i) := by
    have h := one_sub_inv_le_log_of_pos (div_pos (ha (i+1)) (ha i))
    rw [log_div (ha _).ne' (ha _).ne',inv_div] at h
    exact le_trans (le_of_eq (by field_simp [(ha i).ne',(ha (i+1)).ne']; linarith [he i])) h
  have hu (i) : log (a (i+1)) - log (a i) ≤ w/a i := by
    have h := log_le_sub_one_of_pos (div_pos (ha (i+1)) (ha i))
    rw [log_div (ha _).ne' (ha _).ne'] at h
    exact le_trans h (le_of_eq (by field_simp [(ha i).ne',(ha (i+1)).ne']; linarith [he i]))
  have l := sum_le_sum (s := range m) fun i _ => hl i
  have u := sum_le_sum (s := range m) fun i _ => hu i
  rw [sum_range_sub (fun i => log (a i)),h₀,h₁,log_one,zero_sub] at l u
  have eb := sum_range_sub (fun i => w/a i) m
  rw [sum_sub_distrib,h₀,h₁,div_one] at eb
  have hb : w/p ≤ 1/(m*p) := by
    unfold w width
    field_simp
    linarith
  have e : negApprox p m = ∑ i ∈ range m, w/a (i+1) := Fin.sum_univ_eq_sum_range (fun i => w/a (i+1)) m
  rw [e]
  exact ⟨l,by linarith⟩

theorem neg_size {p ε : ℝ} (hp : 0 < p) (he : 0 < ε) :
    ∃ m : ℕ, 0 < m ∧ 1/(m*p) ≤ ε := by
  obtain ⟨m,hm,h⟩ := ((eventually_gt_atTop (0:ℕ)).and (nat_large (mul_pos he hp) 1)).exists
  exact ⟨m,hm,(div_le_iff₀ (by positivity)).mpr (by linarith)⟩

theorem QR.negApprox {X U : Type} [Primcodable U] {u : X → U} {p : X → ℝ} {m : X → ℕ}
    (hp : QR u p) (hm : PR u m) : QR u (fun x => Alg.negApprox (p x) (m x)) := by
  have hw := (QR.one.minus hp).div hm.nr
  apply hm.enumFin.sumR
  intro Y W _ v r j hr hj
  have hs := hw.sub r hr
  exact hs.div ((hp.sub r hr).add (((hj.nadd (PR.const 1)).nr).mul hs))

theorem QR.rat_value {X U : Type} [Primcodable U] {u : X → U} {p : X → ℝ}
    (hp : QR u p) (x : X) : ∃ a : ℚ, p x = a := by
  obtain ⟨_,_,he⟩ := hp
  exact ⟨_,he x⟩

theorem QRational.negApprox (p : ℚ) (m : ℕ) : ∃ a : ℚ, Alg.negApprox p m = a :=
  ((PR.const (u := id (α := Unit)) p).qr.negApprox (PR.const m)).rat_value ()

end Competing.Alg
