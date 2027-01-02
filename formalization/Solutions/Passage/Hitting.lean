module
public import Solutions.Passage.Shorten
public import Solutions.Recurrence.Grid

/-! Finite-chain first positive entry. Dividing the hitting probability
by one plus the horizon gives a nondecreasing value along a selected
path, with a loss of at most one horizon and one state-space factor at
each retained transition. No independence of successive visits is used. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Real
open scoped Classical
namespace Competing
namespace FinChain
variable {X : Type*} [Fintype X] [DecidableEq X]

def hit (Q : FinChain X) (y : X) : ℕ → X → ℝ
  | 0, _ => 0
  | t+1, x => ∑ z, Q.P x z * (if z = y then 1 else hit Q y t z)

def score (Q : FinChain X) (y : X) (t : ℕ) (x : X) := Q.hit y t x / (t+1:ℝ)

variable (Q : FinChain X) (y : X)

@[simp] theorem hit_one (x) : Q.hit y 1 x = Q.P x y := by simp [hit,mul_ite]

theorem hit_nonneg (t x) : 0 ≤ Q.hit y t x := by
  induction t generalizing x with
  | zero => exact le_rfl
  | succ t ih =>
    rw [hit]
    exact sum_nonneg fun z _ => mul_nonneg (Q.nonneg ..) (by split; exact zero_le_one; exact ih _)

theorem hit_le (t x) : Q.hit y t x ≤ 1 := by
  induction t generalizing x with
  | zero => exact zero_le_one
  | succ t ih =>
    rw [hit]
    exact (sum_le_sum fun z _ => mul_le_of_le_one_right (Q.nonneg ..)
      (show (if z = y then 1 else Q.hit y t z) ≤ 1 by split; exact le_rfl; exact ih _)).trans_eq (Q.total x)

theorem hit_mono {m n : ℕ} (h : m ≤ n) (x : X) : Q.hit y m x ≤ Q.hit y n x := by
  have he (t) (x) : Q.hit y t x ≤ Q.hit y (t+1) x := by
    induction t generalizing x with
    | zero => exact Q.hit_nonneg y _ x
    | succ t ih =>
      rw [hit,hit]
      exact sum_le_sum fun z _ => mul_le_mul_of_nonneg_left
        (by split; exact le_rfl; exact ih z) (Q.nonneg ..)
  exact monotone_nat_of_le_succ (f := fun t => Q.hit y t x) (fun t => he t x) h

theorem hit_step (t : ℕ) (x z : X) : Q.P x z * Q.hit y t z ≤ Q.hit y (t+1) x := by
  rw [hit]
  let g := fun z => if z = y then (1:ℝ) else Q.hit y t z
  have hg (z) : Q.hit y t z ≤ g z := by unfold g; split; exact hit_le ..; exact le_rfl
  refine (mul_le_mul_of_nonneg_left (hg z) (Q.nonneg x z)).trans ?_
  exact single_le_sum (f := fun z => Q.P x z * g z) (fun z _ =>
    mul_nonneg (Q.nonneg ..) ((Q.hit_nonneg y _ _).trans (hg z))) (mem_univ z)

theorem score_le (t x) : Q.score y t x ≤ 1 := by
  apply div_le_one_of_le₀ ((Q.hit_le y t x).trans _) (by positivity)
  simp

theorem select (t : ℕ) (x : X) (h : 0 < Q.score y (t+1) x) :
    ∃ z, let v := if z = y then 1 else Q.score y t z
         Q.score y (t+1) x < v ∧
         Q.score y (t+1) x ≤ (t+1:ℝ) * Fintype.card X * Q.P x z * v := by
  let v := fun z => if z = y then 1 else Q.score y t z
  let a := Q.score y (t+1) x
  let w := fun z => (t+1:ℝ) * Q.P x z * (v z - a)
  have hl (z : X) : (if z = y then 1 else Q.hit y t z) ≤ (t+1:ℝ)*v z := by
    unfold v
    by_cases he : z = y
    · simp [he]
    simp only [he,↓reduceIte,score,mul_div_cancel₀ _ (by positivity : (t+1:ℝ) ≠ 0)]
    exact le_rfl
  have hs : a ≤ ∑ z, w z := by
    have he : (t+1:ℝ)*a+a = Q.hit y (t+1) x := by
      unfold a score
      push_cast
      field_simp
    rw [hit] at he
    have hi (z) : Q.P x z * (if z = y then 1 else Q.hit y t z) ≤
        w z + Q.P x z * ((t+1:ℝ)*a) :=
      (mul_le_mul_of_nonneg_left (hl z) (Q.nonneg _ _)).trans_eq (by unfold w; ring)
    have hh := sum_le_sum (s := univ) fun z _ => hi z
    rw [sum_add_distrib,← sum_mul,Q.total,one_mul,← he] at hh
    linarith
  obtain ⟨z,_,hz⟩ := exists_max_image univ w ⟨x,mem_univ _⟩
  have hu : a ≤ (Fintype.card X:ℝ) * w z :=
    hs.trans ((sum_le_sum hz).trans_eq (by simp))
  have hw : 0 < w z := pos_of_mul_pos_right (h.trans_le hu) (by positivity)
  have hp : 0 ≤ (t+1:ℝ) * Q.P x z := mul_nonneg (by positivity) (Q.nonneg ..)
  refine ⟨z,sub_pos.mp (pos_of_mul_pos_right hw hp),hu.trans ?_⟩
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (sub_le_self (v z) h.le) hp) (Nat.cast_nonneg (Fintype.card X))).trans_eq (by ring)

end FinChain

variable {d : ℕ} {D : Arm d} {b : Budget} {m : Counts d}

theorem Cell.valid (x : Cell d b) : ValidCounts b x.val := mem_countSet.mp x.property
def Cell.pt (x : Cell d b) := proportions b x.val
theorem Cell.simplex (x : Cell d b) : Competing.simplex (Cell.pt x) := x.valid.simplex

def Arm.wChain (hD : D.Stochastic) (b : Budget) : FinChain (Cell d b) where
  P x y := D.countStep x.val (wCounts b x.val) y.val
  nonneg _ _ := count_nonneg hD ..
  total x := by
    rw [sum_coe_sort _ (D.countStep x.val (wCounts b x.val))]
    exact count_sum hD x.valid.wip_feasible

/-- The first-entry recursion used inside the shared finite-chain proofs.
Both endpoints prove equality by unfolding with their literal byTime. -/
def Arm.hitRec (D : Arm d) (b : Budget) (y : Counts d) : ℕ → Counts d → ℝ
  | 0, _ => 0
  | n+1, x =>
    ∑ w : Draws x (wCounts b x), D.drawWeight w *
      if destinations w = y then 1 else D.hitRec b y n (destinations w)

theorem Arm.byTime_hit (hD : D.Stochastic) (x y : Cell d b) (t : ℕ) :
    D.hitRec b y.val t x.val = (wChain hD b).hit y t x := by
  induction t generalizing x with
  | zero => rfl
  | succ t ih =>
    rw [hitRec,← count_test D x.valid.wip_feasible
      (fun k => if k = y.val then 1 else hitRec D b y.val t k),
      ← sum_coe_sort,FinChain.hit]
    refine sum_congr rfl fun z _ => ?_
    simp only [wChain,ih,Subtype.val_inj]

theorem Cell.card_le (d : ℕ) (b : Budget) : Fintype.card (Cell d b) ≤ (b.N+1)^d := by
  have hl (x : Cell d b) (i) : x.val i ≤ b.N :=
    (single_le_sum (f := x.val) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans_eq x.valid
  let f := fun x : Cell d b => fun i => (⟨x.val i,Nat.lt_succ_of_le (hl x i)⟩ : Fin (b.N+1))
  have hi : Function.Injective f := fun _ _ he =>
    Subtype.ext (funext fun i => congrArg Fin.val (congrFun he i))
  simpa [Fintype.card_fun,State] using Fintype.card_le_of_injective f hi

end Competing
