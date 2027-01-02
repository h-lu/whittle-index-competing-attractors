module
public import Solutions.Machine.Square

/-! Stage preparation. For each description clip both endpoint
tests at all offsets, and take the maximum gated unary count. The
running maxima require only finitely many registers. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Function
namespace Competing.Calendar.Machine

variable {I J : Type} {p : Scale I} {a b : I → ℕ}
variable {X Y Z W : Type} [Reg X] [Reg Y] [Reg Z] [Reg W]
variable {x : I → X} {y : I → Y} {z : I → Z}
variable {u v : I → Analog}


def peak (f : ℕ → Analog) : ℕ → Analog
  | 0 => clip 0
  | k+1 => max (peak f k) (f k)

theorem bottom (v : Analog) : clip 0 ≤ v := show (clip 0).val ≤ v.val by
  rw [clip_zero];exact v.property.1

theorem ceiling (v : Analog) : v ≤ clip 1 := show v.val ≤ (clip 1).val by
  rw [clip_one];exact v.property.2

theorem peak_le {f : ℕ → Analog} {v : Analog} {n} (h : ∀ j < n, f j ≤ v) :
    peak f n ≤ v := by
  induction n with
  | zero => exact bottom _
  | succ n ih =>
    rw [peak];exact max_le (ih fun j hj => h j (by omega)) (h n (by omega))

theorem le_peak {f : ℕ → Analog} {n j} (h : j < n) : f j ≤ peak f n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [peak]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with rfl|h
    · exact le_max_right ..
    exact (ih h).trans (le_max_left ..)

def compare (s e : ℕ) (x : Analog) :=
  min (dilate (remove x (endpoint s (e-1))) s)
    (dilate (remove (endpoint s e) x) s)
def mask (s e : ℕ) (u : Analog) := peak (fun j => compare s e (dilate u j)) (s+1)
def select (s : ℕ) (u : Analog) :=
  peak (fun k => min (mask s (k+1) u) (encoded (countOnes (k+1) s))) s

namespace Fast

theorem peak {f : I → ℕ → Analog} (ha : Fast p x a) (hs : Small p a)
    (hf : Fast (p.during a) (fun u => (x u.arg,u.k)) (fun u => f u.arg u.k)) :
    Fast p x (fun i => Machine.peak (f i) (a i)) := by
  refine repeatSteps (fun i => Machine.peak (f i)) ha hs bot ?_
  exact previous.maximum ((fst.pair index).thenRun hf)

theorem compare (ha : Fast p x a) (hb : Fast p x b) (hu : Fast p x u)
    (hs : Small p (fun i => allowance (a i))) (ht : Small p b) :
    Fast p x (fun i => Machine.compare (a i) (b i) (u i)) := by
  have hl := ha.endpoint hb.dec hs (ht.mono fun i => Nat.sub_le _ _)
  have hr := ha.endpoint hb hs ht
  exact ((hu.remove hl).dilate ha hs.stage).minimum ((hr.remove hu).dilate ha hs.stage)

theorem mask (ha : Fast p x a) (hb : Fast p x b) (hu : Fast p x u)
    (hs : Small p (fun i => allowance (a i))) (ht : Small p b) :
    Fast p x (fun i => Machine.mask (a i) (b i) (u i)) := by
  refine peak (f := fun i j => Machine.compare (a i) (b i) (Machine.dilate (u i) j)) ha.inc
    hs.stage.inc ?_
  exact (fst.thenRun (ha.pull Cycle.arg)).compare (fst.thenRun (hb.pull Cycle.arg))
    ((fst.thenRun (hu.pull Cycle.arg)).dilate snd hs.stage.inc.index) hs.outer ht.outer

theorem select (ha : Fast p x a) (hu : Fast p x u)
    (hs : Small p (fun i => allowance (a i))) :
    Fast p x (fun i => Machine.select (a i) (u i)) := by
  refine peak (f := fun i k => min (Machine.mask (a i) (k+1) (u i))
    (Machine.encoded (Machine.countOnes (k+1) (a i)))) ha hs.stage ?_
  have ht : Fast (p.during a) (fun v => (x v.arg,v.k)) (fun v => a v.arg) :=
    fst.thenRun (ha.pull Cycle.arg)
  exact (ht.mask snd.inc (fst.thenRun (hu.pull Cycle.arg)) hs.outer hs.stage.index.inc).minimum
    ((snd.inc.countOnes ht hs.outer).encoded)

end Fast
def stageScale : Scale (ℕ × Analog) :=
  ⟨fun z => allowance z.1,fun z => (show 2 ≤ z.1+2 by omega).trans (budget_le z.1)⟩

theorem prepare :
    ∃ (D : Device (ℕ × Analog) Analog) (k : ℕ), ∀ s u,
      D.Result (s,u) (allowance s ^ k) (select s u) := by
  obtain ⟨D,k,hk⟩ := Fast.select (p := stageScale) (x := id) Fast.fst Fast.snd stageScale.small
  exact ⟨D,k,fun s u => hk (s,u)⟩

end Competing.Calendar.Machine
