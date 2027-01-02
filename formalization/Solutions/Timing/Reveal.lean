module
public import Solutions.Timing.Bounds

/-! The calibrated power of two controls both the comparison weight and its separation from every latch and startup error. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Function
open scoped Classical
namespace Competing

open Filter Topology Real
namespace Timing
variable {N r k n i j t a b c : ℕ} {C D : ℝ}


open Calendar.Relay
variable {A B H μ : ℝ} {l h₀ : ℕ}
local notation "κ" => index r N
local notation "n₁" => cut r κ
local notation "j₁" => reveal r κ
local notation "l₁" => finish r κ
local notation "u₁" => deadline r κ
local notation "b₁" => horizon r κ
local notation "H₁" => half κ
local notation "γ" => ceiling N κ
local notation "Z" => spread N n₁
local notation "Y" => amp N n₁
local notation "J" => latch r
local notation "R" => clock r
local notation "E" => error N κ
local notation "D₁" => ((2*unit r:ℕ) : ℝ)

variable {δ : ℚ}
local notation "G" => factor δ

theorem off_center (hr : 1 ≤ r) (hN : 0 < N) (hk : 1 ≤ κ)
    (ha : 0 < A) (hb : 0 < B)
    (he : (B*D₁^2+23*A)*(κ:ℝ)^2*σ N ≤ 1 / 2^b₁) :
    B*Y + 23*(A*E) ≤ decay j₁ := by
  obtain ⟨h₁,_,h₂,_⟩ := magnitudes hr hN hk
  have hh : j₁ ≤ b₁ := by
    have ht : H₁ ≤ κ := Nat.sqrt_le_self _
    unfold reveal horizon;omega
  have hr' := h₁.trans (mul_le_mul_of_nonneg_right
    (le_self_pow₀ (show (1:ℝ) ≤ κ by exact_mod_cast hk) (by decide : (2:ℕ) ≠ 0)) (sigma_pos hN).le)
  apply le_trans _ (decay_anti hh)
  rw [decay,div_pow,one_pow]
  linarith only [he,mul_le_mul_of_nonneg_left h₂ hb.le,mul_le_mul_of_nonneg_left hr' ha.le]

theorem opens (hr : 1 ≤ r) (hN : 0 < N) (hh : h₀ ≤ H₁)
    (hμ : σ N ≤ μ)
    (he : 2*(G+1)*(2:ℝ)^unit r ≤ 2^H₁) :
    (G+1)*decay j₁ ≤ min 1 (μ/2 * R^(j₁-h₀)) := by
  have hp := factor_pos δ
  have hσ := sigma_pos hN
  have hR := clock_one r
  have hm := hσ.trans_le hμ
  have hu : (1:ℝ) ≤ 2^unit r := one_le_pow₀ (by norm_num)
  have ht : H₁ ≤ j₁ := Nat.le_add_left ..
  rw [decay,div_pow,one_pow,mul_one_div]
  apply le_min
  · rw [div_le_iff₀ (by positivity),one_mul]
    exact (le_trans (by linarith only [hp] : G+1 ≤ 2*(G+1))
      (le_mul_of_one_le_right (by positivity) hu)).trans (he.trans
        (pow_le_pow_right₀ (by norm_num) ht))
  have hl := (calibrate hr hN).1.le
  rw [zpow_neg,zpow_natCast,← clock_eq,mul_pow] at hl
  have hh' : 2*(G+1) ≤ 2^H₁ * ((2:ℝ)^unit r)⁻¹ := by
    rw [← div_eq_mul_inv,le_div_iff₀ (by positivity)];exact he
  have hh'' := hh'.trans (mul_le_mul_of_nonneg_left hl (by positivity))
  have hk : onset r κ ≤ j₁-h₀ := by unfold reveal;omega
  have hd : σ N * R^onset r κ ≤ μ * R^(j₁-h₀) :=
    mul_le_mul hμ (pow_le_pow_right₀ hR hk) (by positivity) hm.le
  rw [div_le_iff₀ (by positivity),reveal,pow_add]
  unfold reveal at hd
  linarith only [hh'',mul_le_mul_of_nonneg_left hd (by positivity :
    0 ≤ (2:ℝ)^onset r κ * 2^H₁)]

variable {I : Type} {U : Calendar.Logic.Table I}

def Fits (U : Calendar.Logic.Table I) (r N : ℕ) (δ : ℚ) (A B C : ℝ) (h₀ : ℕ) :=
  let k := index r N
  let n := cut r k
  let u := deadline r k
  u+9 ≤ horizon r k ∧ 1 ≤ ceiling N k * (U.S:ℝ)^(u-finish r k) ∧
  ∀ μ, σ N ≤ μ → Window U δ (A*error N k) n (reveal r k) (finish r k) (horizon r k) h₀
    μ (B*amp N n) (ceiling N k) (C*root k*spread N n)

theorem fit (hr : 1 ≤ r) (hR : (U.R:ℝ) = R) (hJ : (U.S:ℝ) = J)
    (ha : 0 < A) (hb : 0 < B) (hc : 0 < C)
    (hN : 0 < N) (hk : 10 ≤ κ) (hh : h₀ ≤ H₁)
    (hu : 2*C*D₁^2+21*A ≤ κ)
    (hs : (8*C+21*A)/B * root κ ≤ √κ)
    (he : 2*(G+1)*(2:ℝ)^unit r ≤ 2^H₁)
    (hi : (B*D₁^2+23*A)*(κ:ℝ)^2*σ N ≤ 1 / 2^b₁)
    (hj : 20*(κ:ℝ)^4 * σ N * J^(3*H₁) ≤ 1)
    (hl : ((J^4+1)/B)*(κ:ℝ)^4 ≤ (2:ℝ)^H₁)
    (hd : A*E*(2*R)^(n₁+1) ≤ 1/100) :
    Fits U r N δ A B C h₀ := by
  obtain ⟨_,hj₁,hl₁,_,hu₁⟩ := grid hr (show 4 ≤ κ by omega)
  have hk' : 1 ≤ κ := by omega
  have hm := hk'.trans (sizes hr hk').1
  have hσ := sigma_pos hN
  have h₁ := amp_pos hN hm
  have h₂ := spread_pos hN hm
  have h₃ : 0 < γ := by unfold ceiling;positivity
  have h₄ := late hr (by omega : 4 ≤ κ) hN
  refine ⟨by omega,?_,?_⟩
  · rw [hJ,deadline,Nat.add_sub_cancel_left]
    exact h₄.trans (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_left hσ.le (one_le_pow₀ (by exact_mod_cast hk' : 1 ≤ (κ:ℝ))))
      (pow_nonneg (latch_pos _).le _))
  intro μ hμ
  refine ⟨⟨hj₁,hl₁,?_,by positivity,h₃,?_,?_⟩,larger hr hN hk' ha hu hc,
    steady hr hN hk' ha hb hc hs,by positivity,hh.trans (Nat.le_add_left ..),?_⟩
  · rw [hR];exact hd
  · rw [hJ,(length_window hr hk').1,ceiling];linarith only [hj]
  · rw [hJ];exact survives hr hN hk' hb hl
  rw [hR]
  exact le_trans (by linarith only [off_center hr hN hk' ha hb hi])
    (opens hr hN hh hμ he)

theorem fits (hr' : 8 ≤ r) (hR : (U.R:ℝ) = R) (hJ : (U.S:ℝ) = J)
    (ha : 0 < A) (hb : 0 < B) (hc : 0 < C) (δ : ℚ) (h₀ : ℕ) :
    ∀ᶠ N in atTop, Fits U r N δ A B C h₀ := by
  have hr : 1 ≤ r := by omega
  have hg : (2*(1:ℝ))^8 ≤ R := by rw [mul_one];exact pow_le_pow_right₀ (by norm_num) hr'
  have hi : ∀ᶠ N in atTop, let k := index r N; (B*D₁^2+23*A)*(k:ℝ)^2*σ N ≤ 1 / 2^horizon r k := by
    filter_upwards [beats hr le_rfl hg 2 (B*D₁^2+23*A)] with N he
    simpa using he
  have hh : Tendsto (fun N => half (index r N)) atTop atTop :=
    half_large.comp (index_large hr)
  filter_upwards [eventually_gt_atTop 0,(index_large hr).eventually (eventually_ge_atTop 10),
    hh.eventually (eventually_ge_atTop h₀),
    (index_large hr).eventually (tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop (2*C*D₁^2+21*A))),
    (index_large hr).eventually (small_root ((8*C+21*A)/B)),
    (index_large hr).eventually (power 0 (2*(factor δ+1)*(2:ℝ)^unit r)),hi,through hr 4 3 20,
    (index_large hr).eventually (power 4 ((J^4+1)/B)),before hr ha] with N hn hk ht hu hs he hi hj hl hd
  rw [pow_zero,mul_one] at he
  exact fit hr hR hJ ha hb hc hn hk ht hu hs he hi hj hl hd

end Timing
end Competing
