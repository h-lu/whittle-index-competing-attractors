module
public import Solutions.Strike.Event

/-! A geometric tail bound for all subsequent periods conditional on any previous success event. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Function
open scoped Classical
namespace Competing

open Memory Memory.Node Colony
open Empirical
namespace Innovation
variable {m p N K t u : ℕ} {P : Plan m p}

variable {b : Budget} {η : ℝ}

variable {Ω : Type} {T : ℕ} {μ : Chance Ω} {h : P.Admissible} {X : Ω → ℕ → Row m p b.N}



open Real Chance
variable {a s i j k l r n L H : ℕ} {c B D A ε : ℝ} {v : ℕ → ℝ} {d : Ω → Prop}
local notation "e₀" => error P b
local notation "X₀" => fun z => error P b (X z)
local notation "M₀" => (size m p:ℝ)
local notation "J" => jump m p


def calm (b : Budget) (e : ℕ → V (size m p)) (t L n : ℕ) (B : ℝ) :=
  ∀ j, j < n → ∀ i, i < L → hits (m := m) (p := p) b (e (t+j*L+i+1)) 0 (B*2^j)


local notation "runs" => streak (m := m) (p := p) b
local notation "ball" => hits (m := m) (p := p) b
local notation "calms" => calm (m := m) (p := p) b


theorem observed_calm : Known X (t+n*L)
    (fun z => calms ((X₀) z) t L n B) := by
  intro z w he
  apply propext
  have hh (j) (hj : j < n) (i) (hi : i < L) :
      (X₀) z (t+j*L+i+1) = (X₀) w (t+j*L+i+1) := by
    have := Nat.mul_le_mul_right L (show j+1 ≤ n from hj)
    rw [Nat.succ_mul] at this
    exact observed_error (X := X) (P := P) (by omega : t+j*L+i+1 ≤ t+n*L) z w he
  constructor <;> intro hf j hj i hi
  · rw [← hh j hj i hi];exact hf j hj i hi
  rw [hh j hj i hi];exact hf j hj i hi

theorem Law.one_period (hx : Law h b μ T X) (ht : t+n*L ≤ T) (hd : Known X t d)
    (hj : j < n) (hb : 0 < B) :
    μ.pr (fun z => d z ∧ ∃ i, i < L ∧ ¬ball ((X₀) z (t+j*L+i+1)) 0 (B*2^j)) ≤
      L*(μ.pr d*(M₀ / (B*2^j)^2)) := by
  have hh := Nat.mul_le_mul_right L (show j+1 ≤ n from hj)
  rw [Nat.succ_mul] at hh
  refine le_trans ?_ (le_of_eq (congrArg (fun l : ℕ => (l:ℝ)*(μ.pr d*(M₀/(B*2^j)^2))) (card_range L)))
  refine μ.all_le (range L) (fun i z => d z ∧ ¬ball ((X₀) z (t+j*L+i+1)) 0 (B*2^j)) ?_ ?_
  · rintro z ⟨hz,i,hi,hf⟩;exact ⟨i,mem_range.mpr hi,hz,hf⟩
  intro i hi
  have := mem_range.mp hi
  exact hx.outside (by omega) (hd.later (by omega)) (by positivity)

theorem costs (B D : ℝ) (hb : 0 < B) (hd : 0 ≤ D) (n) :
    (∑ j ∈ range n, D / (B*2^j)^2) ≤ 2*D / B^2 := by
  have hh : (∑ j ∈ range n, D / (B*2^j)^2) + 2*D / (B*2^n)^2 ≤ 2*D / B^2 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ,pow_succ (2:ℝ) n,← mul_assoc B,
        show 2*D / (B*2^n*2)^2 = (D/(B*2^n)^2)/2 by ring]
      linarith only [ih,show 0 ≤ D / (B*2^n)^2 by positivity,
        show 2*D / (B*2^n)^2 = 2*(D / (B*2^n)^2) by ring]
  exact (le_add_of_nonneg_right (by positivity)).trans hh

theorem Law.quiet (hx : Law h b μ T X) (ht : t+n*L ≤ T) (hd : Known X t d) (hb : 0 < B) :
    μ.pr (fun z => d z ∧ ¬calms ((X₀) z) t L n B) ≤ μ.pr d*(L*(2*M₀ / B^2)) := by
  let f := fun j z => d z ∧ ∃ i, i < L ∧ ¬ball ((X₀) z (t+j*L+i+1)) 0 (B*2^j)
  refine (μ.incl ?_).trans ((μ.many (range n) f).trans ?_)
  · rintro z ⟨hz,hf⟩
    unfold calm at hf
    push Not at hf
    obtain ⟨j,hj,i,hi,he⟩ := hf
    exact ⟨j,mem_range.mpr hj,hz,i,hi,he⟩
  refine le_trans (sum_le_sum fun j hj => hx.one_period ht hd (mem_range.mp hj) hb) ?_
  rw [← mul_sum,← mul_sum,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (costs _ _ hb (by positivity) _)
    (Nat.cast_nonneg _)) (μ.pos d)

end Innovation
end Competing
