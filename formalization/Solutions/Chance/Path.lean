module
public import Solutions.Chance.Tilt

/-! Finite adaptive experiments. Reweighting each transition preserves the conditional-law identity. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Function
open scoped Classical
namespace Competing
namespace Chance
variable {X Y Z I J : Type}

variable {T s t n : ℕ} {μ : Chance X} {M : X → ℕ → Y} {K : ℕ → Y → Chance Y}

def Known (M : X → ℕ → Y) (t : ℕ) (f : X → Z) :=
  ∀ z w, (∀ j, j ≤ t → M z j = M w j) → f z = f w

def Follows (μ : Chance X) (M : X → ℕ → Y) (K : ℕ → Y → Chance Y) (T : ℕ) :=
  ∀ i, i < T → ∀ G : X → Y → ℝ, Known M i G →
    μ.E (fun z => G z (M z (i+1))) = μ.E (fun z => (K i (M z i)).E (G z))

theorem Known.later {f : X → Z} (h : Known M s f) (hs : s ≤ t) : Known M t f :=
  fun z w he => h z w fun j hj => he j (hj.trans hs)

theorem Follows.step (hf : Follows μ M K T) (ht : t < T) {f : X → ℝ} (h : Known M t f)
    (g : Y → Y → ℝ) :
    μ.E (fun z => f z * g (M z t) (M z (t+1))) =
      μ.E (fun z => f z * (K t (M z t)).E (g (M z t))) := by
  refine (hf t ht (fun z y => f z * g (M z t) y) ?_).trans ?_
  · intro z w he;dsimp only;rw [h z w he,he t le_rfl]
  simp only [mul]

namespace Path
variable (M) (D : ∀ i y, Density (K i y))

def weight (t : ℕ) (z : X) :=
  ∏ i ∈ range t, (D i (M z i)).w (M z (i+1))

theorem succ (t : ℕ) (z) :
    weight M D (t+1) z = weight M D t z * (D t (M z t)).w (M z (t+1)) :=
  prod_range_succ _ _

theorem observed (t) : Known M t (weight M D t) := by
  intro z w he
  refine prod_congr rfl fun j hj => ?_
  rw [he j (mem_range.mp hj).le,he (j+1) (mem_range.mp hj)]

theorem pos (t z) : 0 ≤ weight M D t z := prod_nonneg fun _ _ => Density.pos ..

variable {M} (hf : Follows μ M K T)
include hf

theorem earlier {f : X → ℝ} (h : Known M s f) (hs : s ≤ t) (ht : t ≤ T) :
    μ.E (fun z => weight M D t z * f z) = μ.E (fun z => weight M D s z * f z) := by
  induction t,hs using Nat.le_induction with
  | base => rfl
  | succ t hl ih =>
    refine Eq.trans ?_ (ih (by omega))
    have ho : Known M t (fun z => weight M D t z * f z) := by
      intro z w he;dsimp only;rw [observed M D t z w he,h.later hl z w he]
    have he := hf.step (by omega : t < T) ho (fun y => (D t y).w)
    simpa only [succ,mul_right_comm _ (f _),Density.total,mul_one] using he

def density (hf : Follows μ M K T) : Density μ where
  w := weight M D T
  pos := pos M D T
  total := by
    have he := earlier D hf (f := fun _ => 1) (s := 0) (fun _ _ _ => rfl) (Nat.zero_le T) le_rfl
    unfold weight
    simpa [weight] using he

theorem endpoint {f : X → ℝ} (h : Known M s f) (hs : s ≤ T) :
    (density D hf).law.E f = μ.E (fun z => weight M D s z * f z) :=
  earlier D hf h hs le_rfl
theorem changed : Follows (density D hf).law M (fun i y => (D i y).law) T := by
  intro t ht G hG
  have hl : Known M (t+1) (fun z => G z (M z (t+1))) := by
    intro z w he
    dsimp only
    rw [hG.later (by omega : t ≤ t+1) z w he,he (t+1) le_rfl]
  have hr : Known M t (fun z => (D t (M z t)).law.E (G z)) := by
    intro z w he;dsimp only;rw [hG z w he,he t le_rfl]
  rw [endpoint D hf hl ht,endpoint D hf hr ht.le]
  refine (hf t ht (fun z y => weight M D t z * (D t (M z t)).w y * G z y) ?_ |>
    Eq.trans (μ.congr fun z => by rw [succ])).trans ?_
  · intro z w he
    dsimp only;rw [observed M D t z w he,hG z w he,he t le_rfl]
  simp only [Density.eval,mul_assoc,mul]

open Real
theorem square {c : ℝ} (hc : ∀ i, i < T → ∀ y, (K i y).E (fun a => (D i y).w a ^ 2) ≤ exp c) :
    μ.E (fun z => (density D hf).w z ^ 2) ≤ exp (T*c) := by
  suffices ∀ t, t ≤ T → μ.E (fun z => weight M D t z ^ 2) ≤ exp (t*c) from this T le_rfl
  intro t ht
  induction t with
  | zero => simp [weight]
  | succ t ih =>
    have ho : Known M t (fun z => weight M D t z ^ 2) := by
      intro z w he;dsimp only;rw [observed M D t z w he]
    have he := hf.step ht ho (fun x y => (D t x).w y ^ 2)
    simp only [succ,mul_pow,Nat.cast_add,Nat.cast_one,add_mul,one_mul,exp_add]
    rw [he]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (ih (by omega)) (exp_pos _).le)
    rw [← μ.right]
    exact μ.mono fun z => mul_le_mul_of_nonneg_left (hc _ ht _) (sq_nonneg _)


end Path

end Chance
end Competing
