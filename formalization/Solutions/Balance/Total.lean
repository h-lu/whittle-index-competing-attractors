module
public import Solutions.Balance.Period

/-! Combine one-period cost estimates with the stopped Poisson identity. The exceptional initial segment and the films with detections are both charged. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Filter Topology Real Function
open scoped Classical
namespace Competing
open Memory Colony Empirical
namespace Balance
variable {m p s t u T : ℕ} {P : Plan m p} {h : P.Admissible} {b : Budget}
  {x : Row m p b.N}
  {E : Film m p b.N → Prop} {τ : Film m p b.N → ℕ}
  {f g : Row m p b.N → ℝ} {K : ℝ}
local notation "ν" => reel h b.N T
local notation "X" => actual P b x
local notation "Z" => Film m p b.N
local notation "R" => Row m p b.N

variable {C : Construction (size m p)} {ι : Initial (size m p) b}
  {w : Bias (size m p)} {v : QVec (size m p)}
local notation "gridW" => Bias.grid b w
local notation "onW" => fun y => Bias.grid b w (cell b y)
local notation "cost" => fun y => C.wCost (cell b y)
local notation "centered" => fun y => C.wCost (cell b y) - C.avg ι

variable {i l a : ℕ} {d : Bool} {A ε : ℝ}
def trace (P : Plan m p) (b : Budget) (x : Row m p b.N) (z : Film m p b.N) (i : ℕ) :=
  cell b (actual P b x z i)
local notation "Y" => trace P b x
local notation "loss" => run C d (ν) (Y)
local notation "finalAt" => fun z => (X) z (endAt E τ s u z)

theorem sum_bound {f : ℕ → ℝ} (hn : 0 ≤ A) (hf : ∀ t, |f t| ≤ K)
    (hd : a ≤ s) (hv : l ∣ s-a) (ha : a ≡ 0 [MOD l])
    (hb : ∀ i, a ≤ i → i+l ≤ s → i ≡ 0 [MOD l] →
      |∑ j ∈ range l, f (i+j)| ≤ l * A) :
    |∑ i ∈ range s, f i| ≤ a*K + s*A := by
  obtain ⟨k,hk⟩ := hv
  have hs : s = a + l*k := by omega
  have hh (t) (ht : t ≤ k) : |∑ i ∈ range (a+l*t), f i| ≤ a*K + ((a+l*t:ℕ):ℝ)*A := by
    induction t with
    | zero =>
      rw [Nat.mul_zero,add_zero]
      refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum (fun i _ => hf i)).trans ?_)
      rw [sum_const,card_range,nsmul_eq_mul]
      exact le_add_of_nonneg_right (by positivity)
    | succ t ih =>
      rw [Nat.mul_succ,← add_assoc,sum_range_add]
      have h₁ := hb (a+l*t) (by omega) (by rw [hs,add_assoc,← Nat.mul_succ];exact Nat.add_le_add_left (Nat.mul_le_mul_left l ht) _)
        (ha.add (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right l t)))
      refine (abs_add_le ..).trans ((add_le_add (ih (by omega)) h₁).trans ?_)
      push_cast;exact le_of_eq (by ring)
  rw [hs];exact hh k le_rfl

theorem total (ha : C.D = (P.device.arm v).real) (hg : C.arm.good)
    (hp : C.poisson ι w) (hh : Chance.Stop E τ s) (ht : s+u ≤ T)
    (hn : 0 ≤ A) (hd : a ≤ s) (hv : C.L ∣ s-a) (hz : a ≡ 0 [MOD C.L])
    (hb : ∀ i, a ≤ i → i+C.L ≤ s → i ≡ 0 [MOD C.L] →
      |∑ j ∈ range C.L, (loss) (i+j)| ≤ C.L * A) :
    |(onW) x - (ν).E (fun z => (onW) ((finalAt) z)) -
      s*(rate C d - C.avg ι)| ≤
      ((s+u:ℕ):ℝ)*(C.K * (ν).pr E) + (a*C.K + s*A) := by
  have h1 := stopped_loss (x := x) (h := h) ha hg hp hh ht
  have h2 := sum_bound hn (f := loss) (fun _ => run_bound hg) hd hv hz hb
  have he : (∑ i ∈ range s, (loss) i) =
      (∑ i ∈ range s, (ν).E (fun z => (cost) ((X) z i))) - s*rate C d := by
    simp only [run,fluct,trace,Chance.sub,Chance.const,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul]
  rw [he] at h2
  exact abs_le.mpr (by constructor <;> linarith only [abs_le.mp h1,abs_le.mp h2])

end Balance
end Competing
