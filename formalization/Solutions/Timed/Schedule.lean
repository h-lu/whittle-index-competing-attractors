module
public import Solutions.Timed.Frequency

/-! Common periods and prescribed indices for any bounded number
of steps of uncertainty around the dilated program time. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Filter Topology
namespace Competing.Calendar.Machine.Timed
variable {w : ℕ → ℝ} {i j k l a b c m n d r s t K B : ℕ} {p q ε E F : ℝ}
open scoped Classical

def mark (P : Prop) : ℝ := if P then 1 else 0
def chosenBit (d K : ℕ) (v : Analog) (t : ℕ) : Bool :=
  if Holds d K v t true then true else false
def bad (d K) (v : Analog) (t : ℕ) := ¬ ∃ a, Holds d K v t a
def fixed (d K) (a : Bool) (t) := ∀ v, Holds d K v t a

theorem chosen_correct {v t a} (h : Holds d K v t a) : chosenBit d K v t = a := by
  unfold chosenBit
  cases a with
  | true => exact ite_eq_left h
  | false => exact ite_eq_right (holds_disjoint h)

theorem good_chosen {v t} (h : ¬ bad d K v t) :
    Holds d K v t (chosenBit d K v t) := by
  obtain ⟨a,ha⟩ := not_not.mp h
  rwa [chosen_correct ha]

theorem mark_nonneg (P) : 0 ≤ mark P := by unfold mark;split <;> norm_num
theorem mark_one {P} (h : P) : 1 ≤ mark P := by simp [mark,h]

theorem mass_complement (hij : i ≤ j) (f g : ℕ → ℝ) (h : ∀ t, f t + g t = 1) :
    mass f i j + mass g i j = (j:ℝ)-i := by
  rw [mass,mass,← sum_add_distrib]
  simp only [h,sum_const,Nat.card_Ico,Nat.cast_sub hij,nsmul_eq_mul,mul_one]

theorem marks (P : Bool → Prop) (hd : ∀ a, P a → P (!a) → False) :
    mark (¬ ∃ a, P a) + (mark (P true) + mark (P false)) = 1 := by
  by_cases ht : P true
  · have hg : ¬ P false := hd true ht
    simp [mark,ht,hg]
  by_cases hu : P false <;> simp [mark,ht,hu]

def Regular (d K e r n : ℕ) (v : Analog) (ε : ℝ) :=
  mass (fun t => mark (bad d K v t)) 0 n ≤ ε*n ∧
  ∀ a i j, i ≤ j → j ≤ n →
    |mass (fun t => mark (chosenBit d K v t = a)) i j - ((j:ℝ)-i)*fraction a e r| ≤ ε*n

theorem regular (B K h : ℕ) (hd : 0 < d) {X : Set ℝ} (hx : IsCompact X)
    (hc : ∀ x ∈ X, x ∉ boundaries) (hε : 0 < ε) :
    ∀ᶠ r in atTop, ∀ n, ScaleWindow B r n → ∀ x ∈ X, ∀ v, Loaded v h x →
      Regular d K (programAt x) r n v ε := by
  filter_upwards [frequent B K h hd hx hc (by positivity : 0 < ε/2)] with r hr
  intro n hn x hx v hv
  have H := hr n hn x hx v hv
  let W := fun a t => mark (Holds d K v t a)
  let Y := fun a t => mark (chosenBit d K v t = a)
  constructor
  · have hl (a) := (H a (W a) (fun _ => mark_nonneg _) (fun _ ht => mark_one ht)).lower
      0 n le_rfl (by omega) le_rfl le_rfl
    have he := mass_complement (Nat.zero_le n)
      (fun t => mark (bad d K v t)) (fun t => W true t + W false t) (fun t =>
        marks (Holds d K v t) fun _ => holds_disjoint)
    simp only [mass,sum_add_distrib] at he
    simp only [mass] at hl
    unfold mass
    have ht := hl true
    have hf := hl false
    simp only [Nat.cast_zero,fraction,ite_true,Bool.false_eq_true,ite_false] at ht hf he
    linarith
  intro a i j hij hj
  have hl (b) := (H b (Y b) (fun _ => mark_nonneg _) (fun _ ht => mark_one (chosen_correct ht))).lower
    i j (by omega) hij hj hj
  have ht := mass_complement hij (Y a) (Y (!a)) (by
    intro t;unfold Y;cases chosenBit d K v t <;> cases a <;> norm_num [mark])
  have hh := congrArg (fun x => ((j:ℝ)-i)*x) (fraction_sum a (programAt x) r)
  change |mass (Y a) i j - _| ≤ _
  rw [abs_le]
  constructor <;> nlinarith [hl a,hl (!a)]

theorem common_fixed (B K : ℕ) (hd : 0 < d) :
    ∀ᶠ r in atTop, ∀ n, ScaleWindow B r n → ∀ a,
      (n:ℝ) ≤ 16*((r:ℝ)+3)*mass (fun t => mark (fixed d K a t)) (n/2) (3*n/4) :=
  (compulsory B K hd).mono fun _ h _ hn a =>
    h _ hn a _ (fun _ => mark_nonneg _) fun _ ht => mark_one ht

end Competing.Calendar.Machine.Timed
