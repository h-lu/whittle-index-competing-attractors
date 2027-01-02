module
public import Solutions.Accumulator.Toggle
public import Solutions.Fixed.Gains

/-! Trace the actual working copies back to an ideal powered program. Its first delay and tape values are read from the observed path. -/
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

local notation "readings" => Calendar.read ∘ z
local notation "R" => (U.R:ℝ)
local notation "J" => (U.S:ℝ)

variable {g' : Bool → Gate I}
local notation "uₖ" => fun k d => Signal.u U d ((A) k)
local notation "tₖ" => fun k d => tval U ((A) k) d

local notation "D₀" => ((U.P.sensitivity:ℝ)+1)
local notation "initD" => Circuit.avg C ((A) (a+1)) (ready 0)
local notation "initT" => Circuit.avg C ((A) (a+1)) tape

def Blank (U : Logic.Table I) := ∀ i, U.P.power i = 0

def ideal (prog : Logic.Program I) (d t : ℕ → ℝ) : ℕ → I → ℝ
  | 0 => fun _ => 0
  | l+1 => fun i => Calendar.read (prog.step 1 (d l) (t l) 0 (ideal prog d t l) i)

def port (u val : ℝ) : ℕ → ℝ
  | 0 => u
  | _+1 => val

theorem sensitivity (U : Logic.Table I) : 1 ≤ ((U.P.sensitivity:ℝ)+1) := by
  have hh : (100:ℝ) ≤ U.P.sensitivity := by exact_mod_cast U.P.large
  linarith

theorem step.empty (h : step U p q z η) (hb : Blank U) (hs : Sleeping U p)
    (hw : ∀ j, Group U p (work j) 0) (r : I) (hi : (C).group i = work r) :
    |z i - ((M) p power-1)| ≤ η := by
  have ht := h.eqn hi (by simp [internal])
  have hz : U.inputRow p i ∘ work = fun _ => 0 := funext fun j => (hw j).zero i
  rw [Logic.Table.eqn,hz,hs.tape.zero,(hs.delay _).zero,hs.mute.zero,
    feq _ (by simp [hi])] at ht
  simpa only [Logic.Program.step,Logic.Program.line,hb r,mul_zero,zero_mul,sum_const_zero,
    Rat.cast_zero,zero_add,sub_zero] using ht

theorem On.work_step {g : ℝ} (h : On U p z η) (r : I) {val : I → ℝ}
    (hd : |(M) p (ready 0)-x| ≤ g) (ht : |(M) p tape-e| ≤ g)
    (hw : ∀ i, Around U p (work i) (val i) g) :
    Around U readings (work r) (Calendar.read (U.P.step 1 x e 0 val r)) (η+U.P.sensitivity*g) := by
  intro i hi
  have hh := h.drive.eqn hi (by simp [internal])
  rw [Logic.Table.eqn,h.power.fed (by simp),h.silent.zero,feq _ (by simp [hi]),feq _ (by simp [hi])] at hh
  exact combine_errors (clip_error hh) (U.P.scale_lip r hd ht (fun j => (hw j).send (by simp) i))

namespace Prefix
variable (f : Prefix U w δ β y T a b η m) (hb : Blank U)
include f hb

theorem before_work (hk : 6000 ≤ k) (hu : k ≤ m) (ht : k ≤ a) (r : I) :
    Group U ((A) k) (work r) 0 := by
  induction k,hk using Nat.le_induction generalizing r with
  | base => exact rest_group f.began (by simp)
  | succ k hk ih =>
    intro i hi
    have hv := (f.run hk hu).empty hb (f.first.rest _ hk (by omega)) (ih (by omega) (by omega)) r hi
    exact read_zero (by linarith [(abs_le.mp hv).2,f.first.small k hk ht,f.small] :
      (Zₗ) (k+1) i ≤ 0)

theorem initial_work (hu : a < m) (r : I) :
    Around U ((A) (a+1)) (work r) 0 η := by
  have he := f.early.le
  intro i hi
  have hv := (f.run he hu).empty hb (f.first.rest _ he le_rfl)
    (f.before_work hb he hu.le le_rfl) r hi
  have hl := clip_error hv
  rwa [read_zero (sub_nonpos.mpr (Logic.Table.mean_unit (legal _) power).2)] at hl

theorem track (l : ℕ) (hu : a+1+l ≤ m) (r : I) :
    Around U ((A) (a+1+l)) (work r)
      (ideal U.P (port initD 1) (port initT (Calendar.read (β/w))) l r) (2*η*D₀^l) := by
  have he := f.early
  have hh := f.pos
  induction l generalizing r with
  | zero =>
    rw [Nat.add_zero,ideal,pow_zero,mul_one]
    exact (f.initial_work hb hu r).mono (by linarith)
  | succ l ih =>
    have hr := sensitivity U
    have hg : 2*η ≤ 2*η*D₀^l := le_mul_of_one_le_right (by positivity) (one_le_pow₀ hr)
    have hd : |(M) ((A) (a+1+l)) (ready 0) - port initD 1 l| ≤ 2*η := by
      cases l with
      | zero => rw [port,Nat.add_zero,sub_self,abs_zero];positivity
      | succ l =>
        rw [port,(f.ready_on 0 (by change a+0+2 ≤ a+1+(l+1);omega) (by omega)).avg,sub_self,abs_zero]
        positivity
    have ht : |(M) ((A) (a+1+l)) tape - port initT (Calendar.read (β/w)) l| ≤ 2*η := by
      cases l with
      | zero => rw [port,Nat.add_zero,sub_self,abs_zero];positivity
      | succ l =>
        rw [port]
        exact (show Around U ((A) (a+1+(l+1))) tape (Calendar.read (β/w)) (2*η) from
          fun _ hi => f.loaded (by omega) (by omega) hi).mean
    rw [ideal,Nat.add_succ]
    have hs := f.on (by omega : a < a+1+l) (by omega)
    apply (hs.work_step r (hd.trans hg) (ht.trans hg) (ih (by omega))).mono
    rw [pow_succ]
    linarith only [hg,hh]

end Prefix

end Relay
end Calendar
end Competing
