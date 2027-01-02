module
public import Solutions.Background.Rare

/-! Uniform tests for one memory window. Absolute label thresholds
at each controller form a finite family of open-loop schedules. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Function
open scoped Classical
namespace Competing

open Memory Memory.Node Colony
namespace Background
variable {m p N K t u : ℕ} {P : Plan m p}

open Real

abbrev Cut (m N : ℕ) := Ctrl m → Fin (N+1)
abbrev ListOf (m p N : ℕ) := Fin (p+2) → Cut m N
def rule (w : ListOf m p N) (i : Fin N) : Choices m p :=
  fun t x => match x with
  | ctrl j => if h : t < p+2 then decide (i.val < (w ⟨t,h⟩ j).val) else false
  | _ => false

def mass (P : Plan m p) (N : ℕ) := (P.ε:ℝ)*N
def rate (p : ℕ) (η : ℝ) := Chance.rate (limit p) (limit p) η
def errorBound (P : Plan m p) (N : ℕ) (η : ℝ) := 2*exp (-(rate p η*P.ε)*N)
def center (P : Plan m p) := (P.device.station readTest:ℝ)-1/2

def ready (P : Plan m p) (η : ℝ) (z : Film m p N) :=
  ∀ w : ListOf m p N,
    |∑ i, (residual P (rule w i) (transpose z i) - center P)| ≤ η * mass P N

def members (x : Row m p N) (j : Ctrl m) := univ.filter fun i => x i = ctrl j
def precise (P : Plan m p) (η : ℝ) (x : Row m p N) :=
  ∀ j, |((members x j).card:ℝ) - mass P N*P.width j| ≤ η * mass P N

def clean (P : Plan m p) (η : ℝ) (z : Fin N → Draw m p) :=
  ∀ j : Ctrl m,
    |(∑ i, Chance.ind ((z i).1.dest = some (ctrl j))) - mass P N*P.width j| ≤ η * mass P N

variable {η : ℝ}

theorem ind_eq (Q : Prop) [Decidable Q] : (if Q then (1:ℝ) else 0) = Chance.ind Q := by
  by_cases h : Q <;> simp [h]

theorem clean.precise {z : Fin N → Draw m p} (h : clean P η z) (x : Row m p N) (a) :
    precise P η (advance P z x a) := by
  intro j
  rw [members,← sum_boole]
  simp only [advance,destination,ind_eq]
  exact h j

theorem rate_pos (p) (h : 0 < η) : 0 < rate p η := by
  have hl := lt_of_lt_of_le zero_lt_one (one p)
  unfold rate Chance.rate;positivity

variable (h : P.Admissible)

theorem fixed (hb : ∀ i k, |P.line i k| ≤ 1/4)
    (ha : η ∈ Set.Icc (0:ℝ) 1) (a : Fin N → Choices m p) :
    (reel h N (p+2)).pr (fun z =>
      η*mass P N ≤ |∑ i, (residual P (a i) (transpose z i) - center P)|)
      ≤ errorBound P N η := by
  let ν := column h (p+2)
  have he := Chance.rare (fun _ => ν) (fun i => residual P (a i))
    (one p) (one p) (Rat.cast_pos.mpr h.eps) ha
    (fun _ z => bound _ z hb) (fun i =>
      (ν.incl (q := altered) (p := fun z => residual P (a i) z ≠ 0)
        fun z hz => by_contra fun hn => hz (zero P (a i) z hn)).trans (rare h))
  simp only [ν,Fintype.card_fin,mean,← columns,Chance.pr_map,mul_assoc η] at he
  exact he

theorem union (hb : ∀ i k, |P.line i k| ≤ 1/4) (ha : η ∈ Set.Icc (0:ℝ) 1) (N : ℕ) :
    (reel h N (p+2)).pr (fun z => ¬ready P η z) ≤
    ((N:ℝ)+1)^((m+3)*(p+2))*errorBound P N η := by
  have hw : (Fintype.card (ListOf m p N):ℝ) = ((N:ℝ)+1)^((m+3)*(p+2)) := by
    simp [ListOf,Cut,Ctrl,pow_mul]
  rw [← hw,← card_univ]
  refine Chance.all_le _ _ _ ?_ (fun w _ => fixed h hb ha (rule w))
  intro z hn
  by_contra! he
  exact hn (fun w => (he w (mem_univ _)).le)

end Background
end Competing
