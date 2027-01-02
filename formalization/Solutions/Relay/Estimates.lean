module
public import Solutions.Relay.Series

/-! Bounds on all individual copies also hold for all sender averages, even for a receiver in its own group. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Function
open scoped Classical
namespace Competing

open Memory Function
namespace Calendar
open Logic Logic.Gate
namespace Relay
variable {I : Type} [Fintype I] {U : Logic.Table I} {n s t k l r u a b j T : ℕ}
  {w δ : ℚ} {β η : ℝ} {y : ℕ → ℝ} {i : Fin U.circuit.n}
  {g : Gate I}

local notation "C" => U.circuit
local notation "nn" => U.circuit.n
local notation "B" => U.circuit.layout.board w δ
local notation "L" => period nn
local notation "H" => half nn
local notation "S" => span nn
local notation "D" => (δ:ℝ)
local notation "v" => Signal.activity y
local notation "G" => Board.gates B y
local notation "O" => rows G

local notation "F" => Fin U.circuit.n → ℝ
local notation "Z" => fun t i => Board.raw B i (y (t+slot i.succ))
variable {p q z : Fin U.circuit.n → ℝ}

local notation "A" => fun j : ℕ => rows G (j*L)
local notation "Zₗ" => fun j : ℕ => pre U w δ y (j*L)
local notation "ℳ" => fun j : ℕ => Signal.activity y (j*L)
local notation "Δ" => fun j : ℕ => disturbance U w δ β y (j*L)

local notation "M" => Circuit.avg C
local notation "X" => fun j : ℕ => rows G (j*L-H)
local notation "P" => fun j : ℕ => Circuit.avg C ((A) j) power

variable {m : ℕ} {d c : Bool} {e x : ℝ}
local notation "atG" => fun (j : ℕ) (d : Gate I) => Circuit.avg C ((A) j) d

def Above (U : Logic.Table I) (p : Fin U.circuit.n → ℝ) (g : Gate I) (x : ℝ) :=
  ∀ i, U.circuit.group i = g → x ≤ p i
def Below (U : Logic.Table I) (p : Fin U.circuit.n → ℝ) (g : Gate I) (x : ℝ) :=
  ∀ i, U.circuit.group i = g → p i ≤ x
def Around (U : Logic.Table I) (p : Fin U.circuit.n → ℝ) (g : Gate I) (x e : ℝ) :=
  ∀ i, U.circuit.group i = g → |p i - x| ≤ e

theorem Above.mean (h : Above U p g x) : x ≤ (M) p g := mean_lower h
theorem Below.mean (h : Below U p g x) : (M) p g ≤ x := mean_upper h
theorem Around.mean (h : Around U p g x e) : |(M) p g-x| ≤ e := Circuit.avg_bound h

theorem Above.send (h : Above U p g x) (hp : U.Legal p) (hg : g ≠ fire) (i) :
    x ≤ U.inputRow p i g := (Logic.Table.sender_avg i hg h fun j _ => (hp j).2).1
theorem Below.send (h : Below U p g x) (hp : U.Legal p) (hg : g ≠ fire) (i) :
    U.inputRow p i g ≤ x := (Logic.Table.sender_avg i hg (fun j _ => (hp j).1) h).2
theorem Around.send (h : Around U p g x e) (hg : g ≠ fire) (i) :
    |U.inputRow p i g - x| ≤ e := by
  have hh := Logic.Table.sender_avg i hg (x := p) (a := x-e) (b := x+e)
    (fun j hj => by linarith [(abs_le.mp (h j hj)).1])
    (fun j hj => by linarith [(abs_le.mp (h j hj)).2])
  rw [abs_le];constructor <;> linarith [hh.1,hh.2]

theorem Above.mono (h : Above U p g x) (hh : e ≤ x) : Above U p g e :=
  fun i hi => hh.trans (h i hi)
theorem Below.mono (h : Below U p g x) (hh : x ≤ e) : Below U p g e :=
  fun i hi => (h i hi).trans hh
theorem Around.mono {f : ℝ} (h : Around U p g x e) (hh : e ≤ f) : Around U p g x f :=
  fun i hi => (h i hi).trans hh

theorem Group.around (h : Group U p g x) (he : 0 ≤ e) : Around U p g x e :=
  fun i hi => by rw [h i hi,sub_self,abs_zero];exact he
theorem Above.full (h : Above U p g 1) (hp : U.Legal p) : Group U p g 1 :=
  fun i hi => le_antisymm (hp i).2 (h i hi)

theorem low_read {t : ℝ} (hx : x ≤ 1) (ht : x ≤ t) : x ≤ Calendar.read t :=
  le_min hx (ht.trans (le_max_left ..))
theorem high_read {t : ℝ} (hx : 0 ≤ x) (ht : t ≤ x) : Calendar.read t ≤ x :=
  (min_le_right ..).trans (max_le ht hx)
theorem clip_error {t : ℝ} (h : |t-x| ≤ e) : |Calendar.read t - Calendar.read x| ≤ e :=
  (read_lip ..).trans h

def decay (k : ℕ) := (1/2:ℝ)^k
theorem decay_pos (k) : 0 < decay k := by unfold decay;positivity
theorem decay_le (k) : decay k ≤ 1 :=
  pow_le_one₀ (by norm_num) (by norm_num)
theorem decay_anti : Antitone decay := fun _ _ h => pow_le_pow_of_le_one (by norm_num) (by norm_num) h
theorem decay_next (k) : decay (k+1) = decay k/2 := by unfold decay;rw [pow_succ];ring
theorem decay_cancel (k) : 2^k * decay k = 1 := by unfold decay;rw [← mul_pow];norm_num

end Relay
end Calendar
end Competing
