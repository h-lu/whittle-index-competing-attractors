module
public import Solutions.Chance.Refresh

/-! Two possible future requests, at least one of which rules out the bad event at each prefix. Iteration stays in the original product law. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Function
open scoped Classical
namespace Competing
namespace Chance
variable {X Y Z I J : Type}

variable {s u m j T : ℕ} {p q : (ℕ → X) → Prop} {v : ℝ}

def possible (p : (ℕ → X) → Prop) (s : ℕ) (z : ℕ → X) :=
  ∃ w, p w ∧ ∀ i, i < s → w i = z i

theorem potential (p : (ℕ → X) → Prop) (s : ℕ) : past s (possible p s) := by
  intro z w hw
  apply propext
  exact exists_congr fun v => and_congr Iff.rfl (forall_congr' fun i =>
    forall_congr' fun hi => by rw [hw i hi])

variable (μ : Chance X) (x : X)
theorem after {H : (ℕ → X) → Prop} (ht : u ≤ T) (hp : past s p) (hg : Uses (Ico s u) H) :
    (μ.series T x).pr (fun y => p y ∧ ¬H y) =
    (μ.series T x).pr p * (1 - (μ.series T x).pr H) := by
  rw [← compl]
  exact independent _ _ (s := range s) (t := Ico s u)
    (fun i hi => mem_range.mpr ((mem_Ico.mp hi).2.trans_le ht))
    (disjoint_left.mpr fun i hi hj => (mem_range.mp hi).not_ge (mem_Ico.mp hj).1)
    hp.uses (hg.comp Not)

theorem squeeze {g : Bool → (ℕ → X) → Prop} (hu : s ≤ u) (ht : u ≤ T)
    (hg : ∀ i, Uses (Ico s u) (g i)) (hv : ∀ i, v ≤ (μ.series T x).pr (g i))
    (he : ∀ z w, p z → p w → (∀ i, i < s → z i = w i) → g true z → g false w → False) :
    (μ.series T x).pr (possible p u) ≤ (μ.series T x).pr (possible p s)*(1-v) := by
  let G := possible (fun z => p z ∧ g true z) s
  let F := fun z => possible p s z ∧ ¬G z
  have hG : past s G := potential ..
  have hF : past s F := fun _ _ h => congrArg₂ And (potential p s h) (congrArg Not (hG h))
  let ν := μ.series T x
  have hh : ν.pr F + ν.pr G = ν.pr (possible p s) := by
    rw [pr,pr,← add]
    apply ν.congr
    intro z
    by_cases h : G z
    · have hm : possible p s z := by obtain ⟨w,⟨hw,_⟩,hw'⟩ := h;exact ⟨w,hw,hw'⟩
      simp [F,h,hm]
    simp [F,h]
  refine le_trans (cover _ (q := fun z => F z ∧ ¬g true z)
    (r := fun z => G z ∧ ¬g false z) ?_) ?_
  · rintro z ⟨w,hw,hz⟩
    have hk (j) (h : g j z) : g j w := by
      rw [hg j (fun i hi => hz _ (mem_Ico.mp hi).2)];exact h
    have hs := fun i (hi : i < s) => hz i (by omega)
    by_cases hx : G z
    · right
      refine ⟨hx,fun h => ?_⟩
      obtain ⟨y,⟨hy,hy'⟩,hv⟩ := hx
      exact he y w hy hw (fun i hi => (hv _ hi).trans (hs _ hi).symm) hy' (hk _ h)
    exact Or.inl ⟨⟨⟨w,hw,hs⟩,hx⟩,fun h => hx ⟨w,⟨hw,hk _ h⟩,hs⟩⟩
  rw [after μ x ht hF (hg _),after μ x ht hG (hg _),← hh,add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (sub_le_sub_left (hv _) _) (pos _ _))
    (mul_le_mul_of_nonneg_left (sub_le_sub_left (hv _) _) (pos _ _))

theorem trials (hv : v ≤ 1) (ht : s + j*m ≤ T)
    {g : ℕ → Bool → (ℕ → X) → Prop}
    (hg : ∀ a, s ≤ a → a + m ≤ s + j*m →
      (∀ i, Uses (Ico a (a+m)) (g a i)) ∧
      (∀ i, v ≤ (μ.series T x).pr (g a i)) ∧
      ∀ z w, p z → p w → (∀ i, i < a → z i = w i) → g a true z → g a false w → False) :
    (μ.series T x).pr p ≤ (1-v)^j := by
  let ν := μ.series T x
  have hi (k : ℕ) (hk : k ≤ j) : ν.pr (possible p (s+k*m)) ≤ (1-v)^k := by
    induction k with
    | zero => rw [pow_zero];apply le
    | succ k ih =>
      have hh := Nat.add_le_add_left (Nat.mul_le_mul_right m hk) s
      rw [Nat.succ_mul,← add_assoc] at hh ⊢
      obtain ⟨h₁,h₂,h₃⟩ := hg (s+k*m) (by omega) hh
      rw [pow_succ]
      exact (squeeze μ x (by omega) (hh.trans ht) h₁ h₂ h₃).trans
        (mul_le_mul_of_nonneg_right (ih (by omega)) (sub_nonneg.mpr hv))
  exact (ν.incl fun z hz => ⟨z,hz,fun _ _ => rfl⟩).trans (hi j le_rfl)

end Chance
end Competing
