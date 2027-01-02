module
public import Solutions.Find.Arm

/-! The search checks the actual gradients. Their formulas are
rational even away from the successful search candidates. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset
open scoped Classical
namespace Competing
open Alg
variable {X U : Type} [Primcodable U] {u : X → U}
namespace Memory
open Birth Mass
variable {J I : Type} {p m : ℕ} {a : X → ℚ} {ε : X → ℚ} {S : Table m p}
  {θ : X → Ctrl m → Tilt p}
open Node Calibration
namespace Readable
variable {A : X → Hardware m p} (h : Readable u A)
include h

variable (F : Screen m)

theorem row (a t) (y : Node m p) :
    PR u (fun x => F.row (A x).ρ a t y) := by
  cases y
  case slot b w j =>
    simp only [Screen.row]
    apply PR.fsum
    intro k
    apply PR.mul _ (PR.const _)
    unfold Screen.weight;split
    · exact (h.survival.pow _).mul (PR.const _)
    exact PR.const _
  all_goals simp only [Screen.row];exact PR.const _

theorem cov (a b t y d) : PR u (fun x => F.cov (A x) a b t y d) := by
  let r := h.step d y
  exact (r.eval (f := fun x j => F.row (A x).ρ a t j * F.row (A x).ρ b t j)
    (fun j => (h.row F a t j).mul (h.row F b t j))).minus
      ((r.eval (h.row F a t)).mul (r.eval (h.row F b t)))

theorem gradient (i a b t) : PR u (fun x => F.gradient (A x) i a b t) := by
  simp only [Screen.gradient,Screen.direct,Screen.post]
  refine ((h.cov F _ _ _ _ _).minus (h.cov F _ _ _ _ _)).add (PR.fsum _ fun k => ?_)
  exact ((PR.const 0).minus ((h.effect i k).eval
    (f := fun x y => F.cov (A x) a b (t+(k.val+2)) y false)
    (fun j => h.cov F _ _ _ _ _))).congr fun _ => zero_sub _

end Readable
end Memory

namespace Calendar
open Memory Memory.Calibration
variable {n : ℕ} {B : Board n} {ε : X → ℚ} {θ : X → Trim n}

theorem payment_code (he : PR u ε) (v : Fin n → ℚ) (t i) :
    PR u (fun x => payment B (ε x) v t i) := by
  simp only [payment]
  split
  · cases chooseGate i
    · exact PR.const 0
    exact (he.mul (PR.const B.lam)).mul (PR.const _)
  split
  · exact he.mul (PR.const _)
  exact PR.const _

theorem levy_code {f : X → ℚ} (hf : PR u f) (i : Pos n) :
    PR u (fun x => levy i (f x)) := by
  unfold levy;split
  · exact hf
  exact ((PR.const 0).minus hf).congr fun _ => zero_sub _

theorem reference_code {m p} {A : X → Hardware m p} (h : Readable u A) (G : Screen m) (a b t) :
    PR u (fun x => (A x).station (fun y => G.cov (A x) a b (t+1) y (normal y))) :=
  h.station (fun y => h.cov G a b (t+1) y (normal y))

def amount {n : ℕ} (G : Screen (2*n)) (B : Board n) (v : Fin n → ℚ) (a b)
    (e : ℚ) (D : Hardware (2*n) (memory n)) :=
  ∑ t ∈ range (period n), (D.station (fun y => G.cov D a b (t+1) y (normal y)) +
    ∑ i, payment B e v t i * levy i (G.gradient D i a b t))

theorem amount_eq (B : Board n) (e θ) (G : Screen (2*n)) (v a b) :
    amount G B v a b e (B.apparatus e θ) = entry G B e θ v a b := rfl

theorem score_code {A : X → Hardware (2*n) (memory n)} (h : Readable u A) (he : PR u ε)
    (G : Screen (2*n)) (v : Fin n → ℚ) (a b) :
    PR u (fun x => amount G B v a b (ε x) (A x)) := by
  unfold amount
  apply PR.fsum
  intro t
  refine PR.add (reference_code h G a b t) ?_
  apply PR.fsum
  intro i
  refine (payment_code (B := B) he v t i).mul ?_
  exact levy_code (h.gradient G i a b t) i

theorem entry_code (h : Readable u (fun x => B.apparatus (ε x) (θ x)))
    (G : Screen (2*n)) (v : Fin n → ℚ) (a b) :
    PR u (fun x => entry G B (ε x) (θ x) v a b) := by
  exact (score_code (B := B) h (ε := ε) h.scale G v a b).congr (fun x => amount_eq B _ _ G v a b)

namespace Logic.Table
variable {Y : Type} [Fintype Y] (V : Table Y) {w δ : ℚ} {θ : X → Trim V.circuit.n}

theorem equation_test
    (h : Readable u (fun x => (V.circuit.layout.board w δ).apparatus (ε x) (θ x))) :
    Test u (fun x => V.Calibrated w δ (ε x) (θ x)) := by
  unfold Calibrated
  apply Test.finite
  intro i
  refine (Test.fixed _).imp (Test.finite fun a => Test.finite fun b => ?_)
  exact (h.gradient (V.projection w δ) _ a b _).eq (PR.const 0)

theorem covariance_pr
    (h : Readable u (fun x => (V.circuit.layout.board w δ).apparatus (ε x) (θ x)))
    (v i j) : PR u (fun x => V.covariance w δ (ε x) (θ x) v i j) := by
  have he : PR u ε := h.scale
  exact (entry_code h (V.projection w δ) (V.baseRow v) _ _).div
    ((PR.const 3).mul ((he.mul (PR.const w)).pow 2))

end Logic.Table
end Calendar
end Competing
