module
public import Solutions.Passage.Orbits

/-! Monotone potential along a positive-length path. A last source
in a chosen set can be found without imposing any restriction on the
terminal vertex. This distinction keeps return paths nonempty. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
namespace Competing.Arm
variable {d : ℕ} {D : Arm d} {q τ : ℝ} {x y : V d} {n : ℕ} {a : ℝ}

inductive Descent (D : Arm d) (q τ : ℝ) (P : V d → Prop) : V d → V d → ℝ → Prop
  | one {x y : V d} {a : ℝ} (hx : simplex x) (hy : simplex y) (hx' : P x)
      (ha : 0 ≤ a) (h : D.oneCost q x y ≤ a + τ) : D.Descent q τ P x y a
  | cons {x y z : V d} {a b : ℝ} (hx : simplex x) (hx' : P x)
      (ht : D.Descent q τ P y z b) (hm : b ≤ a)
      (h : D.oneCost q x y + b ≤ a + τ) : D.Descent q τ P x z a

variable {P P' : V d → Prop}

theorem Route.descent (h : D.Route q x y n a) (hD : D.Stochastic) (hP : D.positive)
    (hτ : 0 ≤ τ) (h₁ : ∀ v, P v) : D.Descent q τ P x y a := by
  induction h with
  | one hx hy ha =>
    exact .one hx hy (h₁ _) ((oneCost_nonneg hD hP _ hx hy).trans ha) (by linarith)
  | cons hx ht ha ih =>
    exact .cons hx (h₁ _) ih (by linarith [oneCost_nonneg hD hP q hx ht.start]) (by linarith)

namespace Descent

theorem valid (h : D.Descent q τ P x y a) : simplex x ∧ P x ∧ 0 ≤ a := by
  induction h with
  | one hx _ hx' ha _ => exact ⟨hx,hx',ha⟩
  | cons hx hx' _ hm _ ih => exact ⟨hx,hx',ih.2.2.trans hm⟩

theorem mono (h : D.Descent q τ P x y a) (hP : ∀ v, P v → P' v) :
    D.Descent q τ P' x y a := by
  induction h with
  | one hx hy hx' ha he => exact .one hx hy (hP _ hx') ha he
  | cons hx hx' _ hm he ih => exact .cons hx (hP _ hx') ih hm he

theorem first (h : D.Descent q τ P x y a) :
    ∃ z b, simplex z ∧ 0 ≤ b ∧ b ≤ a ∧ D.oneCost q x z + b ≤ a + τ ∧
      ((z = y ∧ b = 0) ∨ D.Descent q τ P z y b) := by
  cases h with
  | one hx hy hx' ha he => exact ⟨_,0,hy,le_rfl,ha,by simpa using he,.inl ⟨rfl,rfl⟩⟩
  | cons _ _ ht hm he => exact ⟨_,_,ht.valid.1,ht.valid.2.2,hm,he,.inr ht⟩

theorem restrict_or_last (h : D.Descent q τ P x y a) (Q : V d → Prop)
    (hf : ∀ v, P v → ¬ Q v → P' v) :
    D.Descent q τ P' x y a ∨
    ∃ u z b, simplex u ∧ Q u ∧ simplex z ∧ 0 ≤ b ∧ b ≤ a ∧ D.oneCost q u z + b ≤ a + τ ∧
      ((z = y ∧ b = 0) ∨ D.Descent q τ P' z y b) := by
  induction h with
  | @one x y a hx hy hx' ha he =>
    by_cases hq : Q x
    · exact .inr ⟨x,_,0,hx,hq,hy,le_rfl,ha,by simpa using he,.inl ⟨rfl,rfl⟩⟩
    exact .inl (.one hx hy (hf _ hx' hq) ha he)
  | @cons x v y a b hx hx' ht hm he ih =>
    rcases ih with h'|⟨u,z,c,hu,hq,hz,hc,hb,hl,h'⟩
    · by_cases hq : Q x
      · exact .inr ⟨x,v,b,hx,hq,ht.valid.1,ht.valid.2.2,hm,he,.inr h'⟩
      exact .inl (.cons hx (hf _ hx' hq) h' hm he)
    · exact .inr ⟨_,_,_,hu,hq,hz,hc,hb.trans hm,by linarith,h'⟩

end Descent
end Competing.Arm
