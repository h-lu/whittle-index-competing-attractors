module
public import Solutions.Costs.Words

/-! Decomposition of the actual count transition into histogram probabilities. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Real
open scoped Classical
namespace Competing
namespace Word
variable {J : Type} [Fintype J] [DecidableEq J] {n : ℕ} {c : J → ℕ}

def weight (n : ℕ) (c : J → ℕ) (p : J → ℝ) :=
  ∑ w : Fin n → J, if hist w = c then ∏ i, p (w i) else 0

omit [Fintype J] in
theorem fiber (w : Fin n → J) (j : J) (p : J → ℝ) :
    ∏ i : {i // w i = j}, p (w i.val) = p j ^ hist w j := by
  simp_rw [fun i : {i // w i = j} => i.property]
  simp [Fintype.card_subtype,hist]

theorem weight_formula (h : ∑ j, c j = n) (p : J → ℝ) :
    weight n c p = (n.factorial : ℝ) / (∏ j, ((c j).factorial:ℝ)) * ∏ j, p j ^ c j := by
  have hm : (Fintype.card (Words n c) : ℝ) = (n.factorial:ℝ) / ∏ j, ((c j).factorial:ℝ) := by
    apply (eq_div_iff (prod_pos fun _ _ => Nat.cast_pos.mpr (Nat.factorial_pos _)).ne').mpr
    exact_mod_cast count h
  rw [weight,← sum_filter,← hm,Fintype.card_subtype,← nsmul_eq_mul]
  rw [← sum_const]
  refine sum_congr rfl fun w hw => ?_
  rw [← (mem_filter.mp hw).2,← Fintype.prod_fiberwise w]
  exact prod_congr rfl fun j _ => fiber w j p

theorem weight_pos (h : ∑ j, c j = n) {p : J → ℝ} (hp : ∀ j, 0 < p j) :
    0 < weight n c p := by
  rw [weight_formula h]
  exact mul_pos (div_pos (by positivity) (prod_pos fun _ _ => by positivity))
    (prod_pos fun j _ => pow_pos (hp j) _)

theorem log_weight (h : ∑ j, c j = n) {p : J → ℝ} (hp : ∀ j, 0 < p j) :
    log (weight n c p) = log n.factorial - ∑ j, log (c j).factorial + ∑ j, c j * log (p j) := by
  have hr : 0 < ∏ j, ((c j).factorial:ℝ) := prod_pos fun _ _ => by positivity
  have ht : 0 < ∏ j, p j ^ c j := prod_pos fun j _ => pow_pos (hp j) _
  rw [weight_formula h,log_mul (div_pos (by positivity) hr).ne' ht.ne',
    log_div (by positivity) hr.ne',log_prod (fun _ _ => by positivity),
    log_prod (fun j _ => (pow_pos (hp j) _).ne')]
  simp_rw [log_pow]

end Word
variable {d : ℕ} {m l n : Counts d} {D : Arm d}

def drawTable (w : Draws m l) : CountTable d :=
  fun i => Word.hist (w i.1 i.2)

theorem drawTable.valid (w : Draws m l) : NatTable (groups m l) (destinations w) (drawTable w) := by
  refine ⟨fun i => Word.total _,fun j => ?_⟩
  rw [Fintype.sum_prod_type]
  rfl

theorem drawTable.dest {t : CountTable d} (h : NatTable (groups m l) n t)
    {w : Draws m l} (he : drawTable w = t) : destinations w = n := by
  funext j
  rw [← (valid w).col,he,h.col]

namespace Arm

def tabProb (D : Arm d) (m l : Counts d) (t : CountTable d) :=
  ∑ w : Draws m l, if drawTable w = t then D.drawWeight w else 0

theorem tabProb_eq (D : Arm d) (m l : Counts d) (t : CountTable d) :
    D.tabProb m l t = ∏ i, Word.weight (groups m l i) (t i) (D.row i.1 i.2).ofLp := by
  rw [Fintype.prod_prod_type]
  let k := fun i a => Fin (groupSize m l i a) → State d
  let p := fun i a (w : k i a) => if Word.hist w = t (i,a) then ∏ j, D.P a i (w j) else 0
  have ha (i) : ∏ a, Word.weight (groups m l (i,a)) (t (i,a)) (D.row i a).ofLp =
      ∑ w : ∀ a, k i a, ∏ a, p i a (w a) := Fintype.prod_sum (κ := k i) (p i)
  simp_rw [ha]
  rw [Fintype.prod_sum (κ := fun i => ∀ a, k i a) (fun i w => ∏ a, p i a (w a)),tabProb]
  apply sum_congr rfl
  intro w _
  have he : drawTable w = t ↔ ∀ i, ∀ a, Word.hist (w i a) = t (i,a) := by
    rw [funext_iff]
    exact Prod.forall
  simp only [he,drawWeight,p,Fintype.prod_ite_zero]
  split
  · rename_i h
    refine prod_congr rfl fun i _ => ?_
    rw [ite_eq_left (h i)]
  · rename_i h
    obtain ⟨i,hi⟩ := not_forall.mp h
    symm
    apply prod_eq_zero (mem_univ i)
    rw [ite_eq_right hi]

theorem tabProb_pos (hP : D.positive) {t : CountTable d} (h : NatTable (groups m l) n t) :
    0 < D.tabProb m l t := by
  rw [tabProb_eq]
  exact prod_pos fun i _ => Word.weight_pos (h.row i) (hP i.1 i.2)

theorem tabProb_le (hD : D.Stochastic) {t : CountTable d} (h : NatTable (groups m l) n t) :
    D.tabProb m l t ≤ D.countStep m l n := by
  apply sum_le_sum
  intro w _
  have hp : 0 ≤ D.drawWeight w := prod_nonneg fun _ _ =>
    prod_nonneg fun _ _ => prod_nonneg fun _ _ => hD.nonneg ..
  by_cases hw : drawTable w = t
  · simp [hw,drawTable.dest h hw]
  · rw [ite_eq_right hw]
    split <;> first | assumption | exact le_rfl

end Arm
end Competing
