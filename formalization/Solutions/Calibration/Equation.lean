module
public import Solutions.Calibration.Linear

/-! The part of the covariance change from the common reset is
independent of the tilt. Solve each ordered component, then add
it to its transpose to cancel the symmetric derivative. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Function
open scoped Classical
namespace Competing.Memory.Calibration
open Node Mass Birth
variable {m p : ℕ} {i : Ctrl m} {k l : Age p} {A : Hardware m p} {P : Plan m p}
namespace Screen
variable (F : Screen m) {r j : ℕ} {a b : Bool} {q : ℚ}
variable {S : Table m p} {ε : ℚ} {θ : Ctrl m → Tilt p}

def basisReset (p : ℕ) (w : Ctrl m → ℚ) (ε : ℚ) (a t) :=
  let f : Node m p → ℚ := F.row (1-64*ε) a t
  ε * ((∑ i, w i * f (ctrl i)) + 12*f spare + 2*(f first + f mate) + 35*uniform m p f)

theorem reset_expansion (A : Hardware m p) (a t) :
    F.reset A a t = F.basisReset p A.width A.ε a t :=
  A.reset_apply _

abbrev common (S : Table m p) (ε : ℚ) (a t) := F.basisReset p S.width ε a t

theorem common_eq (S : Table m p) (ε θ a t) :
    F.reset (S.make ε θ).device a t = F.common S ε a t :=
  F.reset_expansion _ a t

def residue (S : Table m p) (i) (r : ℕ) (ε : ℚ) (a b : Bool) :=
  ∑ k : Age p, (1-64*ε)^(k.val+2) *
    (F.common S ε a (r+(k.val+2)) * F.drift S ε i b r (k.val+1))

namespace Pairing
variable {F} (W : F.Pairing S i r) {X : Bool → Bool → ℚ}

def columnSum (ε : ℚ) (X : Bool → Bool → ℚ) (a b : Bool) :=
  W.influence ε a b * X a b / 4 + F.residue S i r ε a b

theorem formula (h : (S.make ε θ).Admissible) (hi : ref i = true)
    (hb : F.balanced S i r) (ht : (S.make ε θ).tune i = some (W.tune X)) (a b) :
    F.gradient (S.make ε θ).device i a b r =
      -(W.columnSum ε X a b + W.columnSum ε X b a) := by
  rw [gradient,F.direct_eq (F.at_zero h hi hb a) (F.at_zero h hi hb b)]
  simp only [F.memory_eq h.legal,F.part_eq,W.project h hi ht,F.mean_at h hi,
    F.common_eq,show (S.make ε θ).device.ρ = 1-64*ε from rfl]
  let c := fun a b => (1-64*ε)*W.factor ε a b 0*X a b/4
  let f := fun a b (k : Age p) => (1-64*ε)^(k.val+2) * (1-(1-64*ε)) *
      W.factor ε a b (k.val+1) * X a b /4 + (1-64*ε)^(k.val+2) *
        (F.common S ε a (r+(k.val+2)) * F.drift S ε i b r (k.val+1))
  have hc (a b) : W.columnSum ε X a b = c a b + ∑ k, f a b k := by
    simp only [columnSum,influence,residue,c,f,sum_add_distrib,← sum_div,
      ← sum_mul,add_mul,add_div,add_assoc]
  rw [hc,hc,add_add_add_comm (c a b),neg_add (c a b + c b a),← sum_add_distrib,← sum_neg_distrib]
  congr 1
  · unfold c;ring
  refine sum_congr rfl fun k _ => ?_
  unfold f
  ring

def solution (ε : ℚ) (a b : Bool) :=
  -(4*F.residue S i r ε a b) / W.influence ε a b

def correction (ε : ℚ) := W.tune (W.solution ε)

theorem solve (h : (S.make ε θ).Admissible) (hi : ref i = true)
    (hb : F.balanced S i r) (ht : (S.make ε θ).tune i = some (W.correction ε))
    (hp : ∀ a b, 0 < W.influence ε a b) (a b) :
    F.gradient (S.make ε θ).device i a b r = 0 := by
  have he (a b) : W.columnSum ε (W.solution ε) a b = 0 := by
    rw [columnSum,solution]
    field_simp [(hp a b).ne']
    ring
  rw [W.formula h hi hb ht,he,he,add_zero,neg_zero]

end Pairing
end Screen
end Competing.Memory.Calibration
