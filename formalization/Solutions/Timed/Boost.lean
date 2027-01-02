module
public import Solutions.Machine.Stages

/-! A digital divider for the output phase. The warm-up of stage
s must be small even relative to the preceding stage. Each output
tick is stretched by an explicit counter, independently of its bit. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Function
namespace Competing.Calendar.Machine
open Timer
namespace Timed


abbrev Pace := Play × ℕ × ℕ × ℕ
abbrev State := Clock ⊕ Pace

def enter (p : Play) : State := .inr (p,p.1.1-1,1,0)
def embed : Clock → State :=
  Sum.elim (fun p => .inl (.inl p)) (Sum.elim (fun p => .inl (.inr (.inl p))) enter)

def pace (x : Pace) : State :=
  let (p,i,a,b) := x
  if decide (0 < a) then .inr (p,i,a-1,b+8) else
  if decide (0 < i) then .inr (p,i-1,b,0) else embed (play p)

def step : State → State := Sum.elim (embed ∘ next) pace
def initial (v : Analog) := embed (start v)
def observe : State → Analog × Analog := Sum.elim outputs (fun x => signal x.1)

theorem embed_simple : Simple embed := by
  have z : Simple (fun x : Play => x) := .id
  exact Simple.id.inl.inl.sum (Simple.id.inl.inr.inl.sum
    (z.pair (z.left.left.dec.pair ((Simple.nat 1).pair (Simple.nat 0)))).inr)

theorem pace_simple : Simple pace := by
  have z : Simple (fun x : Pace => x) := .id
  have p := z.left
  have i := z.right.left
  have a := z.right.right.left
  have b := z.right.right.right
  exact a.pos.branch (p.pair (i.pair (a.dec.pair b.inc.inc.inc.inc.inc.inc.inc.inc))).inr
    (i.pos.branch (p.pair (i.dec.pair (b.pair (Simple.nat 0)))).inr
      (embed_simple.comp (play_simple.comp p)))

theorem step_simple : Simple step := (embed_simple.comp next_simple).sum pace_simple
theorem initial_simple : Simple initial := embed_simple.comp start_simple
theorem observe_simple : Simple observe :=
  outputs_simple.sum (outputs_simple.comp Simple.fst.inr.inr)

def delay : ℕ → ℕ → ℕ
  | 0,a => a+1
  | i+1,a => a+1 + delay i (8*a)

def factor (s : ℕ) := delay (s-1) 1

theorem delay_bounds (i a) : a*8^i ≤ delay i a ∧ delay i a + a ≤ 2*a*8^i+(i+1) := by
  induction i generalizing a with
  | zero => simp [delay];omega
  | succ i ih =>
    obtain ⟨hl,hu⟩ := ih (8*a)
    rw [delay,pow_succ]
    have ht : a ≤ a*8^i := Nat.le_mul_of_pos_right _ (by positivity)
    constructor <;> nlinarith

theorem factor_bounds (s) : 8^(s-1) ≤ factor s ∧ factor s ≤ 2*8^(s-1)+(s-1+1) := by
  unfold factor
  have h := delay_bounds (s-1) 1
  omega

theorem factor_pos (s) : 0 < factor s := (show 0 < 8^(s-1) by positivity).trans_le
  (factor_bounds s).1

end Timed
end Competing.Calendar.Machine
