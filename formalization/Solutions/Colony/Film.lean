module
public import Solutions.Colony.Population
public import Solutions.Colony.Separation
public import Solutions.Chance.Series

/-! Switch between time rows and label columns. Physical dates are
states, so that a test through date b uses the first b columns of draws. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Function
open scoped Classical
namespace Competing

open Memory Memory.Node
namespace Colony
variable {m p N K L t u : ℕ}

abbrev Film (m p N : ℕ) := ℕ → Fin N → Draw m p
def transpose (z : Film m p N) : Scroll m p N := fun i t => z t i
variable {P : Plan m p} (h : P.Admissible)

def reel (N T : ℕ) := (day h N).series T (fun _ => blank m p)
def column (T : ℕ) := (source h).series T (blank m p)
theorem columns (N T : ℕ) : (reel h N T).map transpose =
    Chance.batch (fun _ : Fin N => column h T) :=
  Chance.transpose (fun (_ : ℕ) (_ : Fin N) => source h) (range T) (fun _ _ => blank m p)

variable (P) (π : Rule m p N) (x : Row m p N)
def showAt (z : Film m p N) (t) := walk P π x (transpose z) t

@[simp] theorem start (z : Film m p N) : showAt P π x z 0 = x := rfl
theorem succ (z : Film m p N) (t) :
    showAt P π x z (t+1) =
    advance P (z t) (showAt P π x z t) (π t (showAt P π x z t)) := rfl

theorem seen (t) : Chance.past t (fun z => showAt P π x z t) := by
  induction t with
  | zero => exact fun _ _ _ => rfl
  | succ t ih =>
    intro z y he
    dsimp only
    rw [succ,succ,he t (by omega),show showAt P π x z t = showAt P π x y t from
      ih fun i hi => he i (by omega)]

theorem later (t a : ℕ) (z : Film m p N) :
    showAt P π x z (a+t) =
      showAt P (fun i => π (a+i)) (showAt P π x z a) (Chance.shift a z) t := by
  induction t with
  | zero => rw [add_zero,start]
  | succ t ih => rw [← Nat.add_assoc,succ,ih,succ];rfl

variable {P}

theorem observe {f : Film m p N → ℝ} (hf : Chance.past t f) (ht : t ≤ u) :
    (reel h N u).E f = (reel h N t).E f := Chance.truncate _ _ hf ht

theorem tomorrow {G : Film m p N → Row m p N → ℝ}
    (hg : ∀ y, Chance.past t (fun z => G z y)) (hu : t < u) :
    (reel h N u).E (fun z => G z (showAt P π x z (t+1))) =
    (reel h N u).E (fun z =>
      (next h (showAt P π x z t) (π t (showAt P π x z t))).E (G z)) := by
  have he {z w} (hh : ∀ i, i < t → z i = w i) :
      showAt P π x z t = showAt P π x w t := seen P π x t hh
  have h₀ : Chance.past (t+1) (fun z => G z (showAt P π x z (t+1))) := by
    intro z w hw
    dsimp only
    rw [show showAt P π x z (t+1) = showAt P π x w (t+1) from seen P π x (t+1) hw]
    exact hg _ (fun i hi => hw i (by omega))
  have h₁ : Chance.past t (fun z =>
      (next h (showAt P π x z t) (π t (showAt P π x z t))).E (G z)) := by
    intro z w hw
    dsimp only
    rw [he hw]
    exact Chance.congr _ fun y => hg y hw
  rw [observe h h₀ hu,observe h h₁ hu.le,reel,Chance.step]
  apply Chance.congr
  intro z
  rw [← realize,Chance.E_map]
  refine Chance.congr _ fun e => ?_
  have hh (i) (hi : i < t) : update z t e i = z i := update_of_ne hi.ne _ _
  rw [succ,update_self,he hh]
  exact hg _ hh

def test (P : Plan m p) (R : ℕ → Prop) (a b K : ℕ) (z : Film m p N) :=
  crossing x a b P R K (transpose z)

theorem strict {a b K L : ℕ} {R : ℕ → Prop} (hi : Isolated P R)
    {θ c : ℝ} (hθ : 0 < θ) (ht : θ ≤ 1) (hn : 2 ≤ θ*N)
    (hk : (K:ℝ)+2*(θ*N) ≤ L) (hc : 0 ≤ c)
    (hr : (reel h N b).pr (test x P R a b L) ≤ Real.exp (-c*N)) :
    (reel h N b).pr (test x P R a b K) ≤
    (reel h N b).pr (test x P R a b L) * Real.exp (-(θ*c/3)*N) := by
  have he (j) : (reel h N b).pr (test x P R a b j) =
      (Chance.batch (fun _ : Fin N => column h b)).pr (crossing x a b P R j) := by
    rw [← columns];rfl
  rw [he,he];rw [he] at hr
  rw [← Chance.all _ (fun _ _ => blank m p)] at hr ⊢
  exact hi.strict x a b (fun _ => column h b) (fun _ _ => blank m p) hθ ht hn hk hc hr

end Colony
end Competing
