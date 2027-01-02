module
public import Solutions.Balance.Extreme

/-! One-sided stationary estimates from the probability of the destination opposite the comparison sign. Choosing either sign avoids any need to postulate mixing within the expensive orbit. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Filter Topology Real Function
open scoped Classical
namespace Competing
open Memory Colony Empirical
namespace Balance
open Chance
variable {n : ℕ} {C : Construction n} {u d : Bool}
  {L p q x s e v a z R r : ℝ}

def estimate (C : Construction n) (p : ℝ) := (C.L+1:ℝ)*p / (1+C.L*p)
def bonus (C : Construction n) (p : ℝ) := C.cycleCost/(1+C.L*p)

def slope (L p : ℝ) (u d : Bool) := sign u * (if d then 1 else -(L*p))

def floorPr (L p x e : ℝ) (u d : Bool) :=
  ind (d ≠ u) + x * (slope L p u d - e)

theorem bonus_range (C : Construction n) (hp : 0 ≤ p) :
    bonus C p ∈ Set.Icc 0 C.K := by
  have hc : 0 ≤ C.cycleCost := by unfold Construction.cycleCost;positivity
  exact ⟨div_nonneg hc (by positivity),(div_le_self hc (by
    exact le_add_of_nonneg_right (by positivity))).trans C.cycle_le⟩

theorem estimate_bonus (hl : 0 < C.L) (_hp : 0 ≤ p) :
    estimate C p = (C.L:ℝ)*p * bonus C p := by
  unfold estimate bonus Construction.cycleCost
  have hn : (C.L:ℝ) ≠ 0 := by positivity
  rw [← mul_div_assoc]
  congr 1;field_simp

theorem relation (hl : 0 < C.L) (hp : 0 ≤ p) (u d : Bool) :
    bonus C p * slope C.L p u d = sign u * (rate C d - estimate C p) := by
  rw [estimate_bonus hl hp]
  have h : bonus C p * (1+C.L*p) = C.cycleCost :=
    div_mul_cancel₀ _ (by positivity)
  cases d <;> simp only [slope,rate,ite_true,ite_false,Bool.false_eq_true]
  · ring
  rw [← h];ring

theorem algebra (hl : 0 < C.L) (hp : 0 ≤ p) (he : 0 ≤ e) (hs : 0 < s)
    (hv : v*x = s * bonus C p) (hn : 0 ≤ v)
    (hh : floorPr C.L p x e u d ≤ q)
    (hg : off u d v - v*(1-q) - s*e ≤ sign u * z)
    (hz : |z - s*(rate C d - a)| ≤ s*e) :
    sign u * (a - estimate C p) ≤ (C.K+2)*e := by
  have ho : off u d v + v * ind (d ≠ u) = v := by
    by_cases h : d = u <;> simp [off,h]
  have hj : sign u * z ≤ sign u * (s*(rate C d - a)) + s*e := by
    cases u <;> simp only [sign,ite_true,ite_false,Bool.false_eq_true] <;>
      linarith only [abs_le.mp hz]
  have h0 : v*x*(slope C.L p u d-e) ≤ sign u * (s*(rate C d - a)) + 2*s*e := by
    unfold floorPr at hh
    linarith only [ho,hg,hj,mul_le_mul_of_nonneg_left hh hn]
  rw [hv,mul_assoc,mul_sub,relation hl hp] at h0
  apply le_of_mul_le_mul_left _ hs
  linarith only [h0,mul_le_mul_of_nonneg_right (bonus_range C hp).2 (mul_nonneg hs.le he)]

variable {X Ω : Type} {μ : Chance Ω} {G : Bool → X → Prop} {g : X → ℝ}
  {Y : Bool → X → Ω → X}

theorem terminal {y : X} (hr : 0 ≤ r) (Z : Ω → X)
    (hh : ∀ i, sign u * g i ≤ sign u * g y - off u d v + v + r)
    (hl : ∀ i, G (!u) i → sign u * g i ≤ sign u * g y - off u d v) :
    off u d v - v*(1-μ.pr (fun w => G (!u) (Z w))) - r ≤
      sign u * (g y - μ.E (fun w => g (Z w))) := by
  let M := sign u * g y - off u d v
  have hu : μ.E (fun w => sign u * g (Z w)) ≤
      μ.E (fun w => M + v*(1-ind (G (!u) (Z w))) + r) := by
    apply μ.mono
    intro w
    by_cases hz : G (!u) (Z w)
    · rw [yes hz,sub_self,mul_zero,add_zero]
      exact (hl _ hz).trans (le_add_of_nonneg_right hr)
    rw [no hz,sub_zero,mul_one]
    exact hh _
  simp only [Chance.add,Chance.sub,Chance.mul,Chance.const] at hu
  rw [pr];unfold M at hu
  linarith only [hu]

theorem stationary (hl : 0 < C.L) (hp : 0 ≤ p) (he : 0 ≤ e) (hs : 0 < s)
    (hx : 0 < x) (hg : ∀ v, 0 ≤ v → extremal G g u v (s*e))
    (hc : ∀ d y, G d y → |g y - μ.E (fun w => g (Y d y w)) - s*(rate C d - a)| ≤ s*e)
    (hpr : ∀ d y, G d y → floorPr C.L p x e u d ≤ μ.pr (fun w => G (!u) (Y d y w))) :
    sign u * (a - estimate C p) ≤ (C.K+2)*e := by
  have hv := div_nonneg (mul_nonneg hs.le (bonus_range C hp).1) hx.le
  obtain ⟨d,y,hy,hu,hn⟩ := hg _ hv
  exact algebra hl hp he hs (div_mul_cancel₀ _ hx.ne') hv (hpr d y hy)
    (terminal (mul_nonneg hs.le he) (Y d y) hu hn) (hc d y hy)

end Balance
end Competing
