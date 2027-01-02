module
public import Solutions.Observation.Prefix
public import Solutions.Accumulator.Reader

/-! An uncertified program bit may attenuate the signed increment. Clipping is monotone as well as nonexpansive. -/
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

variable {ε : ℚ} {θ : Trim U.circuit.n} {q₀ τ : ℝ} {m : ℕ}
  {x e : ℕ → Space U.circuit.n} {d : Bool}
local notation "Ω₀" => Board.apparatus B ε θ
local notation "β₀" => Hardware.β Ω₀ q₀
local notation "Dₜ" => Signal.readings B ε θ q₀ x
local notation "Aₜ" => fun k : ℕ => rows Dₜ (k*L)

variable {c : Bool} {u₁ : ℝ}
local notation "ρ₀" => ((ε:ℝ)*w)⁻¹
local notation "K" => settledFrom δ r
local notation "W" => fun j d => ((ε:ℝ)*w)⁻¹ * Signal.running B ε θ U.coeff d e (j+1)
local notation "R" => (U.R:ℝ)
local notation "uₖ" => fun k d => Signal.u U d ((A) k)
local notation "tₖ" => fun k d => tval U ((A) k) d

open Machine

theorem clipped (X Y : ℝ) :
    min 0 Y ≤ Calendar.read (X+sgn true*Y/2) - Calendar.read (X+sgn false*Y/2) ∧
    Calendar.read (X+sgn true*Y/2) - Calendar.read (X+sgn false*Y/2) ≤ max 0 Y := by
  have hh := read_lip (X+sgn true*Y/2) (X+sgn false*Y/2)
  have he : X+sgn true*Y/2-(X+sgn false*Y/2) = Y := by norm_num [sgn,sign];ring
  rw [he] at hh
  rcases le_total 0 Y with hy|hy
  · rw [min_eq_left hy,max_eq_right hy]
    rw [abs_of_nonneg hy] at hh
    exact ⟨sub_nonneg.mpr (read_mono (by linarith)),(le_abs_self _).trans hh⟩
  rw [min_eq_right hy,max_eq_left hy]
  rw [abs_of_nonpos hy] at hh
  exact ⟨by linarith only [(abs_le.mp hh).1],sub_nonpos.mpr (read_mono (by linarith))⟩

theorem On.partial_step (h : On U p z η) (d : Bool) :
    min 0 (Signal.u U d p)-2*η ≤ gval U (Calendar.read ∘ z) d ∧
    gval U (Calendar.read ∘ z) d ≤ max 0 (Signal.u U d p)+2*η := by
  have ht := abs_le.mp (h.toggle_eq d true).mean
  have hf := abs_le.mp (h.toggle_eq d false).mean
  have hh := clipped ((Circuit.avg C) p (work (U.P.out d))/4 -
    (Circuit.avg C) p weight/8) (Signal.u U d p)
  rw [gval,delta]
  constructor <;> linarith only [ht.1,ht.2,hf.1,hf.2,hh.1,hh.2]

def sample (U : Logic.Table I) (w δ : ℚ) (y : ℕ → ℝ) (r j : ℕ) (d : Bool) :=
  if settledFrom δ r < j then
    tval U (rows ((U.circuit.layout.board w δ).gates y) ((j+1)*period U.circuit.n)) d
  else 0

def stepFee (U : Logic.Table I) (w δ ε : ℚ) (θ : Trim U.circuit.n) (r : ℕ) :=
  prefixFee U w δ ε θ r + 4 + 2 * ((settledFrom δ r:ℝ)+1)^2

local notation "P₀" => prefixFee U w δ ε θ r
local notation "P₁" => stepFee U w δ ε θ r
local notation "V" => sample U w δ y r
local notation "gₖ" => fun k d => gval U ((A) (k+1)) d

theorem Prefix.sample_step (f : Prefix U w δ β y T a b η m)
    (hk : K ≤ k) (hu : k+2 ≤ m) (hm : Margin η b) (d : Bool) :
    |V (k+1) d - V k d - (gₖ) k d| ≤ (2 + 2*((K:ℝ)+1)^2)*η := by
  have he := settled_after δ r;have hl := f.late;have hs := f.early
  have ht := f.final_step (by omega : a+2 ≤ k+1) hu
    (hm.earlier f.pos.le (by have := f.within;omega)) d
  have h₁ : |(tₖ) (k+1) d - V k d| ≤ 2*((K:ℝ)+1)^2*η := by
    rw [sample]
    split
    · dsimp only;rw [sub_self,abs_zero];have := f.pos;positivity
    have hh : |(tₖ) (k+1) d| ≤ 2*((k+1:ℕ):ℝ)^2*η := by
      rw [mul_assoc];exact (f.twins (by omega : 6000 ≤ k+1) (by omega) d).2.2.mean
    rw [sub_zero,show K = k by omega]
    push_cast at hh
    exact hh
  rw [sample,ite_eq_left (by omega : K < k+1),abs_le]
  constructor <;> linarith only [(abs_le.mp ht).1,(abs_le.mp ht).2,
    (abs_le.mp h₁).1,(abs_le.mp h₁).2]

structure Comparison (r p m : ℕ) (input₀ : Analog) (X Y : ℕ → Bool → ℝ) (E : ℝ) : Prop where
  zero : ∀ d, Y 0 d = 0
  nonneg : 0 ≤ E
  partial_step : ∀ k, k+2 ≤ m → ∀ d,
    min 0 (X k d)-E ≤ Y (k+1) d-Y k d ∧ Y (k+1) d-Y k d ≤ max 0 (X k d)+E
  exact_step : ∀ k, k+2 ≤ m → ∀ c, Timed.Holds r p input₀ k c → ∀ d,
    |Y (k+1) d-Y k d-(if d = c then X k d else 0)| ≤ E

theorem step_fee (h : Signal.Path B ε θ q₀ x e) :
    0 ≤ P₀ ∧ 0 ≤ P₁ := by
  have hp : 0 < (ε:ℝ) := h.pos
  have hw : 0 < (w:ℝ) := h.built.valid.lam
  have hh (d : Bool) : 0 ≤ initialFee U w δ ε θ r d := sum_nonneg fun _ _ => Signal.fee_nonneg _
  have ht : 0 ≤ ∑ c : Bool, (initialFee U w δ ε θ r c + 2 * |Signal.edgeFee B ε θ U.coeff c|) :=
    sum_nonneg fun c _ => add_nonneg (hh c) (by positivity)
  have he : 0 ≤ P₀ := by
    unfold prefixFee
    exact add_nonneg (by positivity) (mul_nonneg (by positivity) ht)
  exact ⟨he,by unfold stepFee;exact add_nonneg (add_nonneg he (by norm_num)) (by positivity)⟩

end Relay
end Calendar
end Competing
