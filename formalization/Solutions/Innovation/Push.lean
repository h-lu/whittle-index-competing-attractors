module
public import Solutions.Innovation.Project
public import Solutions.Chance.Two
public import Solutions.Chance.Path

/-! Both reservoir atoms have uniform positive mass for each label. Moving mass between them adds exactly the prescribed drift. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Function
open scoped Classical
namespace Competing

open Memory Memory.Node Colony
open Empirical
namespace Innovation
variable {m p N K t u : ℕ} {P : Plan m p}

variable {b : Budget} {η : ℝ}

variable {Ω : Type} {T : ℕ} {μ : Chance Ω} {h : P.Admissible} {X : Ω → ℕ → Row m p b.N}

open Real Chance
variable {c r : ℝ}

def Margin (h : P.Admissible) (c : ℝ) :=
  ∀ a x, Pair (kernel h a x) (pool true) (pool false) c

theorem room (h : P.Admissible) : ∃ c, 0 < c ∧ Margin h c := by
  let f : Bool × Node m p × Bool → ℝ := fun v => (kernel h v.1 v.2.1).pm (pool v.2.2)
  obtain ⟨v,_,hv⟩ := exists_min_image univ f ⟨(true,pool true,true),mem_univ _⟩
  have hp : 0 < f v := by
    dsimp [f,kernel]
    rw [pm_rational]
    exact Rat.cast_pos.mpr (h.legal.step_pos ..)
  exact ⟨_,hp,fun a x => ⟨hp,hv (a,x,true) (mem_univ _),hv (a,x,false) (mem_univ _)⟩⟩

def increment (f : Node m p → ℝ) := f (pool true) - f (pool false)

variable (hc : Margin h c) (hr : |r / √b.N| ≤ c)
def push (hc : Margin h c) (hr : |r / √b.N| ≤ c) (x : Row m p b.N) :
    Density (next h x (take b.K x)) :=
  Density.many fun i => (hc (take b.K x i) (x i)).shift hr

theorem push_square (x : Row m p b.N) :
    (next h x (take b.K x)).E (fun y => (push hc hr x).w y ^ 2) ≤ exp (2/c*r^2) := by
  unfold push Colony.next
  rw [Density.square]
  refine (Finset.prod_le_prod₀ (fun i _ => lower _ fun _ => sq_nonneg _) (fun i _ =>
    ((hc _ _).square hr).trans ((add_comm ..).trans_le (add_one_le_exp _)))).trans_eq ?_
  rw [prod_const,card_univ,Fintype.card_fin,← exp_nat_mul,div_pow,sq_sqrt b.N_real.le]
  congr 1
  have := b.N_real
  field_simp

theorem mean (x : Row m p b.N) (f : Node m p → ℝ) :
    (push hc hr x).law.E (scaled P b f x) = r * increment f := by
  have he (i) : ((hc (take b.K x i) (x i)).shift hr).law.E ((group h b x i).offset f) =
      r/√b.N * increment f := by
    rw [Pair.expectation]
    change (group h b x i).E ((group h b x i).offset f) + _ = _
    simp only [offset_zero,zero_add,offset,increment,sub_sub_sub_cancel_right]
  have heq : scaled P b f x = fun y => (∑ i, (group h b x i).offset f (y i)) / √b.N :=
    funext fun y => scaled_eq h ..
  unfold push Colony.next
  simp only [Density.tensor,heq,Chance.div,Chance.sum,marginal,he,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul]
  have := b.sqrt_pos
  field_simp
  rw [sq_sqrt b.N_real.le]
  ring

end Innovation
end Competing
