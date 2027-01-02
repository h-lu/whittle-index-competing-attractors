module
public import Solutions.Coupling.History

/-! Finite preparation hypotheses for the two basins, with exact service at the memory boundary and a positive lock only on the old primary. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Function
open scoped Classical
namespace Competing

open Memory Memory.Node Colony
open Background
namespace Empirical
variable {m p N K t u : ℕ} {P : Plan m p}

variable {b : Budget} {η : ℝ}

open Calendar Calendar.Logic.Table.Frame Island
variable {I : Type} [Fintype I] {U : Logic.Table I}
variable {a d r l s T : ℕ} {κ : ℝ} {w δ ε : ℚ} {θ : Trim U.circuit.n}
  {x : Row (2*U.circuit.n) (memory U.circuit.n) b.N}
  {z : Film (2*U.circuit.n) (memory U.circuit.n) b.N} {init : Bool}
local notation "nn" => U.circuit.n
local notation "B₁" => U.circuit.layout.board w δ
local notation "A" => Memory.Table.make (Board.table B₁) ε θ
local notation "D" => (δ:ℝ)
local notation "β₀" => Hardware.β (Board.apparatus B₁ ε θ) b.alpha
local notation "X" => actual A b x z
local notation "Vₜ" => v A b x z
local notation "Yₜ" => y A b x z
local notation "R" => Colony.residue nn d
local notation "Y" => probe A d a init b.K z
local notation "L" => period nn
local notation "H" => half nn
local notation "S" => Calendar.span nn
local notation "J" => rounds w
local notation "R₁" => Logic.Table.readyAt nn J (start nn)


def prepared (n j a : ℕ) := Logic.Table.readyAt n j (start n) + 4*Calendar.span n ≤ a

structure FromZero (U : Logic.Table I) (w δ ε : ℚ) (θ : Trim U.circuit.n)
    (b : Budget) (x : Row (2*U.circuit.n) (memory U.circuit.n) b.N)
    (z : Film (2*U.circuit.n) (memory U.circuit.n) b.N) (a : ℕ) : Prop where
  late : prepared U.circuit.n (rounds w) a
  empty : ∀ t, a ≤ t+2*Calendar.span U.circuit.n → t < a →
    v ((U.circuit.layout.board w δ).table.make ε θ) b x z t = 0
  gates : ∀ s, a ≤ s+2*Calendar.span U.circuit.n → s+half U.circuit.n ≤ a →
    U.Cold w δ (y ((U.circuit.layout.board w δ).table.make ε θ) b x z) s

structure FromOne (U : Logic.Table I) (w δ ε : ℚ) (θ : Trim U.circuit.n)
    (b : Budget) (x : Row (2*U.circuit.n) (memory U.circuit.n) b.N)
    (z : Film (2*U.circuit.n) (memory U.circuit.n) b.N) (a d r : ℕ) : Prop where
  late : prepared U.circuit.n (rounds w) a
  primary : d < period U.circuit.n
  opposite : r < period U.circuit.n
  pair : r ≡ d+half U.circuit.n [MOD period U.circuit.n]
  empty : ∀ t, a ≤ t+2*Calendar.span U.circuit.n → t < a → Colony.residue U.circuit.n r t →
    v ((U.circuit.layout.board w δ).table.make ε θ) b x z t = 0
  lit : ∀ t, a ≤ t+2*Calendar.span U.circuit.n → t < a → Colony.residue U.circuit.n d t →
    34/100 ≤ v ((U.circuit.layout.board w δ).table.make ε θ) b x z t
  filled : ∀ t, a ≤ t+blockLen U.circuit.n → t < a → Colony.residue U.circuit.n d t →
    let path := actual ((U.circuit.layout.board w δ).table.make ε θ) b x z
    ∀ i, lane (path t i) → take b.K (path t) i = true
  gates : ∀ s, a ≤ s+2*Calendar.span U.circuit.n → s+half U.circuit.n ≤ a →
    (s ≡ d [MOD period U.circuit.n] → U.Steady w δ
      (y ((U.circuit.layout.board w δ).table.make ε θ) b x z) s) ∧
    (s ≡ r [MOD period U.circuit.n] → U.Cold w δ
      (y ((U.circuit.layout.board w δ).table.make ε θ) b x z) s)

theorem prepared.late {n j a} (ha : prepared n j a) :
    start n + margin n (Calendar.count n) ≤ a := by
  unfold prepared Logic.Table.readyAt Calendar.after at ha;omega
theorem prepared.early {n j a} (ha : prepared n j a) : start n ≤ a :=
  (Nat.le_add_right ..).trans ha.late

theorem FromZero.set (h : FromZero U w δ ε θ b x z a) (d) :
    initialized A b x z a d false := by
  intro _ u hu hl _
  exact h.empty _ (by rw [twice];omega) hl

theorem FromOne.set (h : FromOne U w δ ε θ b x z a d r) :
    initialized A b x z a r false := by
  intro _ u hu hl
  exact h.empty _ (by rw [twice];omega) hl

theorem sync_first (ha : start nn ≤ a)
    (h : ∀ t, a ≤ t+blockLen nn → t < a → R t →
        ∀ i, lane (X t i) → take b.K (X t) i = init)
    (hu : a ≤ u+blockLen nn) (ht : u < a) (hr : R u) :
    synced A b x z d a init u := by
  intro i hi
  have hc : Common (X u) (Y u) := common (by
    unfold start at ha;have := twice nn;have := span_eq nn;omega)
  rw [policy,ite_eq_left (And.intro hr ((hc.lane_eq _).mp hi)),ite_eq_left ht]
  exact h u hu ht hr i hi

end Empirical
end Competing
