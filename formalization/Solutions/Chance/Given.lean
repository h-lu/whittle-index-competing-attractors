module
public import Solutions.Chance.Tilt
public import Solutions.Chance.Events
public import Solutions.Chance.Series

/-! Conditioning a finite law and disintegrating at a bounded observable date. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Function
open scoped Classical
namespace Competing
namespace Chance
variable {X Y Z I J : Type}

variable {μ : Chance X} {p : X → Prop}

def given (h : 0 < μ.pr p) : Chance X :=
  Density.law (μ := μ) ⟨fun x => ind (p x) / μ.pr p,
    fun x => div_nonneg (ind₀ _) h.le,by rw [μ.div];exact div_self h.ne'⟩

theorem given_eval (h : 0 < μ.pr p) (f) :
    (given h).E f = μ.E (fun x => ind (p x) * f x) / μ.pr p := by
  simp only [given,Density.eval,div_mul_eq_mul_div,μ.div]

theorem given_pr (h : 0 < μ.pr p) (q) :
    (given h).pr q = μ.pr (fun x => p x ∧ q x) / μ.pr p := by
  rw [pr,given_eval];simp only [pr,meet]

theorem given_le (h : 0 < μ.pr p) (q) :
    (given h).pr q ≤ μ.pr q / μ.pr p := by
  rw [given_pr]
  exact div_le_div_of_nonneg_right (μ.incl fun _ hx => hx.2) h.le

theorem given_ae (h : 0 < μ.pr p) {x} (hx : 0 < (given h).pm x) : p x := by
  by_contra hp
  have he : (given h).pm x = 0 := by
    rw [pm,given_eval]
    have e : (fun y => ind (p y) * (if y = x then (1:ℝ) else 0)) = (fun _ => 0) := by
      funext y;by_cases hy : y = x <;> simp [hy,hp]
    rw [e,μ.const,zero_div]
  exact hx.ne' he

structure Stop (p : (ℕ → X) → Prop) (τ : (ℕ → X) → ℕ) (s : ℕ) : Prop where
  before : ∀ z, p z → τ z < s
  seen : ∀ i, i < s → past i (fun z => p z ∧ τ z = i)

theorem Stop.split {μ : Chance (ℕ → X)} {p : (ℕ → X) → Prop} {τ : (ℕ → X) → ℕ} {s : ℕ}
    (ht : Stop p τ s) (hp : 0 < μ.pr p) (f : (ℕ → X) → ℝ) :
    (given hp).E f = (∑ i ∈ range s, μ.E fun z => ind (p z ∧ τ z = i) * f z) / μ.pr p := by
  rw [given_eval, ← μ.sum _ (fun z i => ind (p z ∧ τ z = i) * f z)]
  congr 1
  apply μ.congr
  intro z
  by_cases hz : p z
  · simp only [hz,true_and,one_mul,ind,ite_mul,zero_mul]
    simp [ht.before z hz]
  simp [hz]

end Chance
end Competing
