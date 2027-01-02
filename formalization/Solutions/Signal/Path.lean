module
public import Solutions.Signal.Truncate
public import Solutions.Route.Compensation
public import Solutions.Empirical.Gates

/-! Sample paths of the measured delay equation, with an innovation at each arrival including the zero initial innovation. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Function
open scoped Classical
namespace Competing

open Memory Memory.Node Colony
open Empirical Calibration
namespace Signal
variable {m p n : ℕ} {P : Plan m p} {A : Hardware m p}
variable {v : V (size m p)} {b : Budget} {t : ℕ}

open Calendar Mass
variable {B : Board n} {ε : ℚ} {θ : Trim n} {w : Bool → Fin n → ℚ} {a : Bool}
local notation "nn" => 2*n
local notation "L" => period n
local notation "H" => B.apparatus ε θ
local notation "Q" => B.table.make ε θ
local notation "D" => Node (2*n) (memory n)
local notation "Vn" => V (size (2*n) (memory n))

variable {e : ℕ → V (size (2*n) (memory n))} {l T : ℕ} {η : ℝ}

structure Path (B : Board n) (ε : ℚ) (θ : Trim n) (q : ℝ) (x e : ℕ → Space n) : Prop where
  built : B.Built ε θ
  simplex : ∀ u, Competing.simplex (x u)
  step : ∀ u, x (u+1) = ((B.table.make ε θ).device.arm 0).real.fluid q (x u) + e (u+1)
  zero : e 0 = 0
  mass : ∀ u, Competing.mass (e u) = 0


theorem diff_mass (h : P.device.Legal) (b : Budget) (R : ℕ → Row m p b.N) (u : ℕ) :
    mass (Innovation.error P b R u) = 0 := by
  cases u with
  | zero => simp [Innovation.error,mass]
  | succ u =>
    have hz := Arm.fluid_simplex (h.stochastic 0) b.alpha (Empirical.simplex (R u))
    have hy := (Empirical.simplex (R (u+1))).2
    simp only [Innovation.error,Innovation.diff,Innovation.centre,mass,PiLp.sub_apply,sum_sub_distrib]
    exact sub_eq_zero.mpr (hy.trans hz.2.symm)

theorem diff_step (P : Plan m p) (b : Budget) (R : ℕ → Row m p b.N) (u : ℕ) :
    point b (R (u+1)) = (P.device.arm 0).real.fluid b.alpha (point b (R u)) +
      Innovation.error P b R (u+1) := by
  rw [Innovation.error,Innovation.diff,Innovation.centre,add_sub_cancel]

theorem empirical (h : B.Built ε θ) (b : Budget) (R : ℕ → Row (2*n) (memory n) b.N) :
    Path B ε θ b.alpha (fun t => point b (R t)) (Innovation.error Q b R) := by
  exact ⟨h,fun u => Empirical.simplex _,fun u => diff_step Q b R u,rfl,diff_mass (P := Q) h.legal b R⟩

def inputs (B : Board n) (ε : ℚ) (θ : Trim n) (q : ℝ) (x : ℕ → Space n) (t) (j : Fin n) :=
  let A := B.apparatus ε θ
  (A.y q (x t) - Memory.tail (A.measured (x t)) (gate j)) / B.lam

def readings (B : Board n) (ε : ℚ) (θ : Trim n) (q : ℝ) (x : ℕ → Space n) (t) (j) :=
  let A := B.apparatus ε θ
  B.x (A.measured (x t)) j (A.y q (x t))

namespace Path

variable {x : ℕ → Space n} {q : ℝ} {i : Fin n} {k : Step n}
local notation "Y" => Hardware.y H q ∘ x
local notation "s₀" => Hardware.measured H ∘ x
local notation "Z" => inputs B ε θ q x
local notation "X" => readings B ε θ q x

variable (h : Path B ε θ q x e)
include h

theorem admissible : (Q).Admissible := h.built.valid.fits.admissible h.built.slow h.built.trim

theorem evolve (u : ℕ) : x (u+1) = ((H).arm 0).real.fluid q (x u) + e (u+1) := by
  unfold Board.apparatus
  exact h.step u

theorem measured (ht : 0 < t) (j : Pos n) :
    (s₀) t j = B.w j + widths (e t) j / (ε:ℝ) := by
  cases t with
  | zero => omega
  | succ u =>
    have hp := (H).preset_fluid 0 _ (h.simplex u) q
    rw [comp_apply,h.evolve,Hardware.measured,widths,PiLp.add_apply,add_div,hp,
      mul_div_cancel_left₀ _ h.built.legal.eps_real.ne']
    rfl

theorem nonneg (t) (j : Pos n) : 0 ≤ (s₀) t j :=
  div_nonneg ((h.simplex t).1 _) h.built.legal.eps_real.le

theorem tail (ht : 0 < t) (i : Fin n) :
    Memory.tail ((s₀) t) (gate i) = B.start i + Memory.tail (widths (e t)) (gate i)/(ε:ℝ) := by
  rw [← show Memory.tail B.w (gate i) = _ from B.tail_gate i]
  simp only [Memory.tail,h.measured ht,sum_add_distrib,sum_div]

theorem noise (t) :
    scan (2*n) (memory n) (h.built.legal.noise e t) = scan (2*n) (memory n) (e t) +
      ∑ k : Step n, scan (2*n) (memory n)
        ((h.built.legal.Q.forward^ticks k) (e (back t k))) := by
  rw [Hardware.Legal.noise,map_sum,sum_range_succ',add_comm,← Fin.sum_univ_eq_sum_range,
    pow_zero,Nat.sub_zero]
  rfl

end Path

end Signal
end Competing
